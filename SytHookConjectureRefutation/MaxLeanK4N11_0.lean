/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
import SytHookConjectureRefutation.MaxLeanK4N10_5 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N11_0_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [SMask.empty, SMask.empty, s0_0])
  let s0_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s0_3 := (SMask.node [SMask.empty, s0_0, SMask.empty, s0_2])
  let s0_4 := (SMask.node [SMask.empty, s0_1, s0_3])
  let s0_5 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_6 := (SMask.node [s0_0, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf]), s0_5])
  let s0_7 := (SMask.node [s0_1, SMask.empty, s0_6])
  let s0_8 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s0_9 := (SMask.node [s0_2, s0_5, SMask.empty, SMask.empty, s0_8])
  let s0_10 := (SMask.node [s0_3, s0_6, SMask.empty, s0_9])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s0_4]), (SMask.node [s0_4, s0_7, s0_10])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, s0_0])]), s0_7, s0_10]), SMask.empty, (SMask.node [s0_10, SMask.empty, SMask.empty, (SMask.node [s0_9, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s0_8, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])

def k4N11_0_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_2 := (SMask.node [SMask.empty, SMask.empty, s1_0, s1_1])
  let s1_3 := (SMask.node [SMask.empty, SMask.empty, s1_2])
  let s1_4 := (SMask.node [SMask.empty, s1_1])
  let s1_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s1_6 := (SMask.node [SMask.empty, s1_1, SMask.empty, SMask.empty, s1_5])
  let s1_7 := (SMask.node [SMask.empty, s1_2, SMask.empty, s1_6])
  let s1_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s1_9 := (SMask.node [s1_0, SMask.empty, SMask.empty, s1_8])
  let s1_10 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_11 := (SMask.node [s1_1, SMask.empty, s1_8, SMask.empty, s1_10])
  let s1_12 := (SMask.node [s1_2, SMask.empty, s1_9, s1_11])
  let s1_13 := (SMask.node [(SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s1_0])]), SMask.empty, s1_12])
  let s1_14 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s1_15 := (SMask.node [s1_5, s1_10, SMask.empty, SMask.empty, SMask.empty, s1_14])
  let s1_16 := (SMask.node [s1_6, s1_11, SMask.empty, SMask.empty, s1_15])
  let s1_17 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s1_4])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s1_3, (SMask.node [SMask.empty, s1_2, SMask.empty, s1_4])])]), (SMask.node [(SMask.node [SMask.empty, s1_3, s1_7]), s1_13, (SMask.node [s1_7, s1_12, SMask.empty, s1_16])])]), (SMask.node [(SMask.node [SMask.empty, s1_13, (SMask.node [s1_17, s1_12, SMask.empty, s1_16])]), SMask.empty, (SMask.node [(SMask.node [s1_17, (SMask.node [SMask.empty, SMask.empty, s1_9, s1_11]), SMask.empty, s1_16]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s1_11, SMask.empty, SMask.empty, s1_15]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [s1_15, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s1_14, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])])

def k4N11_0_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_2 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_1])
  let s2_3 := (SMask.node [SMask.empty, SMask.empty, s2_1])
  let s2_4 := (SMask.node [SMask.empty, SMask.empty, s2_2, s2_3])
  let s2_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_6 := (SMask.node [SMask.empty, SMask.empty, s2_1, SMask.empty, s2_5])
  let s2_7 := (SMask.node [SMask.empty, s2_5])
  let s2_8 := (SMask.node [SMask.empty, s2_6, SMask.empty, SMask.empty, s2_7])
  let s2_9 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_3])
  let s2_10 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_11 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_12 := (SMask.node [s2_1, SMask.empty, SMask.empty, s2_10, s2_11])
  let s2_13 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_14 := (SMask.node [s2_5, SMask.empty, s2_11, SMask.empty, SMask.empty, s2_13])
  let s2_15 := (SMask.node [s2_6, SMask.empty, s2_12, SMask.empty, s2_14])
  let s2_16 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [s2_9, SMask.empty, (SMask.node [s2_2, SMask.empty, SMask.empty, s2_12]), s2_15])])
  let s2_17 := (SMask.node [s2_9, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_12]), s2_15])
  let s2_18 := (SMask.node [SMask.empty, SMask.empty, s2_12, SMask.empty, s2_14])
  let s2_19 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_20 := (SMask.node [SMask.empty, s2_13, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_19])
  let s2_21 := (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_7]), s2_18, SMask.empty, SMask.empty, (SMask.node [s2_7, s2_14, SMask.empty, SMask.empty, SMask.empty, s2_20])])
  let s2_22 := (SMask.node [SMask.empty, s2_14, SMask.empty, SMask.empty, SMask.empty, s2_20])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_0]), (SMask.node [SMask.empty, SMask.empty, s2_0])])]), (SMask.node [SMask.empty, s2_4, SMask.empty, (SMask.node [SMask.empty, s2_3])])])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_4]), (SMask.node [SMask.empty, s2_4, SMask.empty, s2_8])]), s2_16, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_2, s2_6]), SMask.empty, s2_8]), s2_17, SMask.empty, s2_21])])]), (SMask.node [(SMask.node [SMask.empty, s2_16, (SMask.node [SMask.empty, s2_17, SMask.empty, s2_21])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_10, s2_11])]), (SMask.node [SMask.empty, SMask.empty, s2_12, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_11, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])]), SMask.empty, s2_21]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s2_18, SMask.empty, SMask.empty, s2_22]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [s2_22, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s2_20, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s2_19, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])])])

def k4N11_0_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_0])
  let s3_2 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_1])
  let s3_3 := (SMask.node [SMask.empty, SMask.empty, s3_2, (SMask.node [SMask.empty, SMask.empty, s3_1])])
  let s3_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_5 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_0, s3_4])
  let s3_6 := (SMask.node [SMask.empty, SMask.empty, s3_4])
  let s3_7 := (SMask.node [SMask.empty, SMask.empty, s3_5, SMask.empty, s3_6])
  let s3_8 := (SMask.node [SMask.empty, s3_7, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_6])])
  let s3_9 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_10 := (SMask.node [s3_0, SMask.empty, SMask.empty, SMask.empty, s3_9])
  let s3_11 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_12 := (SMask.node [s3_4, SMask.empty, SMask.empty, s3_9, SMask.empty, s3_11])
  let s3_13 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_6])
  let s3_14 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_9])
  let s3_15 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_16 := (SMask.node [s3_6, SMask.empty, (SMask.node [s3_4, SMask.empty, SMask.empty, s3_15, SMask.empty, s3_11]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_11])])
  let s3_17 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [s3_2, SMask.empty, SMask.empty, (SMask.node [s3_5, SMask.empty, SMask.empty, s3_10, s3_12])]), (SMask.node [s3_13, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_14, s3_12]), SMask.empty, s3_16])])])
  let s3_18 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_9])
  let s3_19 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_10, s3_12])
  let s3_20 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_15])
  let s3_21 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_22 := (SMask.node [SMask.empty, SMask.empty, s3_11, SMask.empty, SMask.empty, SMask.empty, s3_21])
  let s3_23 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_21])
  let s3_24 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_25 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_9, SMask.empty, s3_24])
  let s3_26 := (SMask.node [SMask.empty, SMask.empty, s3_12, SMask.empty, SMask.empty, s3_22])
  let s3_27 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_28 := (SMask.node [SMask.empty, s3_22, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_21, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_27])])
  let s3_29 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_15, SMask.empty, s3_24])
  let s3_30 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_31 := (SMask.node [SMask.empty, SMask.empty, s3_24, SMask.empty, SMask.empty, SMask.empty, s3_30])
  let s3_32 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_33 := (SMask.node [s3_4, SMask.empty, SMask.empty, s3_15, SMask.empty, s3_24])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_3])])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_2])]), (SMask.node [SMask.empty, s3_3, SMask.empty, s3_8])]), s3_17, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_2, s3_7]), SMask.empty, s3_8]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_10, s3_18])]), (SMask.node [s3_13, SMask.empty, s3_19, SMask.empty, s3_16])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_20, s3_18]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_9, SMask.empty, s3_11]), SMask.empty, SMask.empty, s3_22])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_23])])])])])]), (SMask.node [(SMask.node [SMask.empty, s3_17, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_10, s3_25])]), (SMask.node [s3_13, SMask.empty, s3_19, SMask.empty, (SMask.node [s3_6, SMask.empty, s3_12, SMask.empty, SMask.empty, s3_22])])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_19, SMask.empty, s3_26]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_26, SMask.empty, SMask.empty, SMask.empty, s3_28])])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_20, s3_29])]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_14, s3_18]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_29, SMask.empty, SMask.empty, s3_31])])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_20, s3_25]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_18, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_30])])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_15]), SMask.empty, SMask.empty, s3_23]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_23, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_30])])])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_32]), s3_29]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_33, SMask.empty, SMask.empty, s3_31])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_33, SMask.empty, SMask.empty, s3_23]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_23, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_21])])])]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_32, SMask.empty, s3_24]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_11, SMask.empty, SMask.empty, SMask.empty, s3_30])]), SMask.empty, SMask.empty, SMask.empty, s3_28]), SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_27])])])])])])])])])

def k4N11_0_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s4_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_0])
  let s4_2 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_1])
  let s4_3 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_2, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_1])])])
  let s4_4 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_5 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_6 := (SMask.node [s4_0, SMask.empty, SMask.empty, SMask.empty, s4_4, s4_5])
  let s4_7 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_5])
  let s4_8 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_4])
  let s4_9 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_8])
  let s4_10 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_2, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_6]), (SMask.node [s4_1, SMask.empty, SMask.empty, s4_6, SMask.empty, s4_7])])]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_9, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_4, s4_5]), SMask.empty, s4_7])])])])])
  let s4_11 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_8])
  let s4_12 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_9, s4_11])
  let s4_13 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_12])
  let s4_14 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_15 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_14])
  let s4_16 := (SMask.node [s4_0, SMask.empty, SMask.empty, SMask.empty, s4_4])
  let s4_17 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_18 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_19 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_18])
  let s4_20 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_21 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_20])
  let s4_22 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_21, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_20])])])
  let s4_23 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_19])
  let s4_24 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_19, SMask.empty, s4_21])])])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_3])]), s4_10, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_2])]), SMask.empty, s4_3]), (SMask.node [SMask.empty, SMask.empty, s4_13, (SMask.node [SMask.empty, SMask.empty, s4_12])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_11])])])])])]), (SMask.node [(SMask.node [SMask.empty, s4_10, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_13, (SMask.node [SMask.empty, SMask.empty, s4_12, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_8, SMask.empty, s4_15]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_15])])])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_9, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_16])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_16, SMask.empty, s4_15]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_15, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_14])])])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_7]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_5, SMask.empty, SMask.empty, s4_14]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_14, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_17])])]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_17])])])])])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_19, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_18])])])]), (SMask.node [SMask.empty, SMask.empty, s4_12, SMask.empty, s4_22])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_23, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_8, SMask.empty, s4_21])])])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_23, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_19, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_18, SMask.empty, SMask.empty, s4_20])])]), SMask.empty, s4_22]), SMask.empty, SMask.empty, s4_24]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_24])])])])])])

def k4N11Out_0 : List (List Tableau) :=
[
  [[[1, 2, 5], [3, 7], [4, 8], [6, 10], [9, 11]], [[1, 2, 5], [3, 6], [4, 8], [7, 10], [9, 11]]],
  [[[1, 3], [2, 5], [4, 6], [7, 8], [9, 10], [11]], [[1, 3], [2, 4], [5, 6], [7, 8], [9, 10], [11]], [[1, 2], [3, 5], [4, 6], [7, 8], [9, 10], [11]], [[1, 2], [3, 4], [5, 6], [7, 8], [9, 10], [11]]],
  [[[1, 3], [2, 4], [5, 7], [6, 8], [9, 10], [11]], [[1, 2], [3, 4], [5, 7], [6, 8], [9, 10], [11]]],
  [[[1, 3, 10], [2, 4], [5, 6], [7, 9], [8], [11]], [[1, 2, 10], [3, 4], [5, 6], [7, 9], [8], [11]]],
  [[[1, 3], [2, 4], [5, 6], [7, 9], [8, 10], [11]], [[1, 2], [3, 4], [5, 6], [7, 9], [8, 10], [11]]],
  [[[1, 3], [2, 4], [5, 6], [7, 8], [9, 11], [10]], [[1, 2], [3, 4], [5, 6], [7, 8], [9, 11], [10]]],
  [[[1, 3], [2, 4], [5, 6], [7, 10], [8, 11], [9]], [[1, 2], [3, 4], [5, 6], [7, 10], [8, 11], [9]]],
  [[[1, 3, 11], [2, 4], [5, 6], [7, 9], [8], [10]], [[1, 2, 11], [3, 4], [5, 6], [7, 9], [8], [10]]],
  [[[1, 3], [2, 4], [5, 6], [7, 9], [8, 11], [10]], [[1, 2], [3, 4], [5, 6], [7, 9], [8, 11], [10]]],
  [[[1, 5], [2, 6], [3, 7], [4], [8], [9], [10], [11]], [[1, 5], [2, 6], [3, 7], [4, 8], [9], [10], [11]]],
  [[[1, 3], [2, 4], [5, 6], [7, 9], [8], [10], [11]], [[1, 2], [3, 4], [5, 6], [7, 9], [8], [10], [11]]],
  [[[1, 6], [2, 7], [3, 8], [4], [5], [9], [10], [11]], [[1, 6], [2, 7], [3, 8], [4, 9], [5], [10], [11]]],
  [[[1, 5], [2, 7], [3, 8], [4], [6], [9], [10], [11]], [[1, 5], [2, 7], [3, 8], [4, 9], [6], [10], [11]]],
  [[[1, 3], [2, 4], [5, 6], [7, 10], [8], [9], [11]], [[1, 2], [3, 4], [5, 6], [7, 10], [8], [9], [11]]],
  [[[1, 4], [2, 5], [3, 10], [6], [7], [8], [9], [11]], [[1, 4], [2, 5], [3, 6], [7, 10], [8], [9], [11]]],
  [[[1, 3], [2, 4], [5, 7], [6, 10], [8], [9], [11]], [[1, 2], [3, 4], [5, 7], [6, 10], [8], [9], [11]]],
  [[[1, 5], [2, 6], [3, 10], [4], [7], [8], [9], [11]], [[1, 5], [2, 6], [3, 7], [4, 10], [8], [9], [11]]]
]

theorem k4N11_0_check :
    checkMaskedSYTRefine 7 k4N11_0_m0 [k4N11_0_m4, k4N11_0_m3, k4N11_0_m2, k4N11_0_m1] ((k4N11Cand.drop 0).take 63) k4N11Out_0 = true := by
  decide +kernel

theorem k4N11_0_refines :
    ClassRefines 4 11 ((k4N11Cand.drop 0).take 63) k4N11Out_0 :=
  classRefines_of_checkMaskedSYT 7 k4N11_0_m0 k4N11_0_m4 [k4N11_0_m3, k4N11_0_m2, k4N11_0_m1] k4N11_0_check

end SytHookConjectureRefutation.MaxLean
