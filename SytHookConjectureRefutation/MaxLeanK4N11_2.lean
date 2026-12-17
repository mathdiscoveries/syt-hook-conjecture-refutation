/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
public import SytHookConjectureRefutation.MaxLeanSYTWord
import SytHookConjectureRefutation.MaxLeanK4N11_1 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N11_2_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_2 := (SMask.node [s0_0, s0_0, s0_1])
  let s0_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_4 := (SMask.node [s0_0, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), s0_3])
  let s0_5 := (SMask.node [s0_1, s0_3, SMask.empty, (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])])
  let s0_6 := (SMask.node [s0_2, s0_4, s0_5])
  let s0_7 := (SMask.node [s0_3, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf]), (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])])
  let s0_8 := (SMask.node [s0_5, s0_7])
  let s0_9 := (SMask.node [s0_6, (SMask.node [s0_4, SMask.empty, s0_7]), s0_8])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), s0_2]), s0_6]), s0_9]), (SMask.node [s0_9, SMask.empty, (SMask.node [s0_8])])])])

def k4N11_2_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [s1_0, s1_0])
  let s1_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_3 := (SMask.node [s1_0, s1_0, s1_2])
  let s1_4 := (SMask.node [SMask.empty, s1_2])
  let s1_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_6 := (SMask.node [s1_5, s1_2])
  let s1_7 := (SMask.node [s1_1, s1_3, s1_6])
  let s1_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s1_9 := (SMask.node [s1_0, SMask.empty, s1_8])
  let s1_10 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_11 := (SMask.node [s1_2, s1_8, s1_5, s1_10])
  let s1_12 := (SMask.node [s1_3, s1_9, s1_11])
  let s1_13 := (SMask.node [s1_6, s1_11])
  let s1_14 := (SMask.node [s1_11, SMask.empty, (SMask.node [s1_5, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])])])
  let s1_15 := (SMask.node [s1_12, SMask.empty, s1_14])
  let s1_16 := (SMask.node [s1_13, s1_14])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s1_0]), s1_1]), (SMask.node [s1_1, s1_3, s1_4])]), (SMask.node [s1_7, (SMask.node [s1_3, s1_9, (SMask.node [s1_5, s1_8, s1_5, s1_10])]), (SMask.node [(SMask.node [s1_5, s1_0]), s1_11])])]), (SMask.node [(SMask.node [s1_7, s1_12, s1_13]), s1_15, s1_16])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s1_1, s1_1, s1_6]), s1_12, s1_13]), s1_15, s1_16]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [s1_4, s1_11]), s1_14])])])])])

def k4N11_2_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s2_1 := (SMask.node [s2_0, s2_0])
  let s2_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_3 := (SMask.node [s2_2])
  let s2_4 := (SMask.node [s2_2, s2_2])
  let s2_5 := (SMask.node [s2_4, s2_4])
  let s2_6 := (SMask.node [s2_0, s2_2])
  let s2_7 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_8 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_9 := (SMask.node [SMask.empty, s2_7, s2_8])
  let s2_10 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s2_11 := (SMask.node [s2_2, s2_10, s2_7])
  let s2_12 := (SMask.node [s2_4, s2_11, s2_9])
  let s2_13 := (SMask.node [SMask.empty, s2_2])
  let s2_14 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_15 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_16 := (SMask.node [s2_8, SMask.empty, s2_14, s2_15])
  let s2_17 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_18 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_19 := (SMask.node [s2_8, s2_17, SMask.empty, s2_18])
  let s2_20 := (SMask.node [SMask.empty, s2_16, s2_19])
  let s2_21 := (SMask.node [s2_7, s2_7, s2_8])
  let s2_22 := (SMask.node [s2_7, s2_2])
  let s2_23 := (SMask.node [s2_7, SMask.empty, s2_14, s2_15])
  let s2_24 := (SMask.node [s2_8, s2_7])
  let s2_25 := (SMask.node [s2_7, SMask.empty, s2_17, s2_15])
  let s2_26 := (SMask.node [s2_21, s2_25, s2_19])
  let s2_27 := (SMask.node [s2_2, s2_10])
  let s2_28 := (SMask.node [s2_7, s2_7])
  let s2_29 := (SMask.node [s2_4, s2_27, s2_28])
  let s2_30 := (SMask.node [s2_8, s2_17])
  let s2_31 := (SMask.node [s2_19])
  let s2_32 := (SMask.node [SMask.empty, s2_7])
  let s2_33 := (SMask.node [s2_32, s2_28])
  let s2_34 := (SMask.node [SMask.empty, s2_14, SMask.empty, s2_18])
  let s2_35 := (SMask.node [s2_22, s2_25, s2_34])
  let s2_36 := (SMask.node [s2_8, s2_14, SMask.empty, s2_18])
  let s2_37 := (SMask.node [s2_36])
  let s2_38 := (SMask.node [s2_9, s2_25, s2_36])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_1, s2_3]), (SMask.node [s2_3, s2_1])]), (SMask.node [s2_5, (SMask.node [s2_6, (SMask.node [s2_0, (SMask.node [SMask.leaf]), s2_7]), s2_9]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_8])])])]), (SMask.node [(SMask.node [s2_5, s2_12, (SMask.node [s2_13, (SMask.node [s2_7, SMask.empty, s2_8])])]), (SMask.node [(SMask.node [s2_6, s2_11, s2_9]), (SMask.node [(SMask.node [s2_0, s2_10]), SMask.empty, (SMask.node [s2_8, SMask.empty, s2_14])]), s2_20]), (SMask.node [SMask.empty, s2_20])])]), (SMask.node [(SMask.node [(SMask.node [s2_5, s2_12, (SMask.node [s2_13, s2_21])]), (SMask.node [(SMask.node [s2_4, s2_11, s2_21]), (SMask.node [(SMask.node [s2_2, s2_10, s2_8]), SMask.empty, s2_16]), (SMask.node [s2_22, s2_23, s2_19])]), (SMask.node [(SMask.node [s2_24, s2_21]), s2_26])]), (SMask.node [(SMask.node [s2_29, (SMask.node [s2_11, SMask.empty, s2_23]), (SMask.node [s2_21, s2_23, s2_19])]), SMask.empty, (SMask.node [(SMask.node [s2_9, (SMask.node [s2_7, SMask.empty, s2_14]), s2_30]), SMask.empty, s2_31])]), (SMask.node [(SMask.node [s2_33, (SMask.node [s2_21, s2_25, s2_30])]), (SMask.node [(SMask.node [s2_9, (SMask.node [s2_7, SMask.empty, s2_17]), s2_30]), SMask.empty, s2_31])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_5, (SMask.node [s2_4, s2_27]), (SMask.node [s2_13, (SMask.node [s2_7])])]), (SMask.node [s2_29, (SMask.node [(SMask.node [s2_0, s2_10, s2_8]), SMask.empty, (SMask.node [s2_8, SMask.empty, s2_17, s2_15])]), s2_35]), (SMask.node [(SMask.node [s2_24, s2_28]), s2_26])]), (SMask.node [(SMask.node [(SMask.node [s2_4, s2_3, s2_28]), (SMask.node [s2_11, SMask.empty, s2_25]), s2_35]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [s2_8, SMask.empty, SMask.empty, s2_15]), s2_36]), SMask.empty, s2_37])]), (SMask.node [(SMask.node [s2_33, s2_26]), (SMask.node [(SMask.node [s2_9, s2_25, s2_19]), SMask.empty, s2_37])])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_32]), s2_38]), (SMask.node [s2_38, SMask.empty, (SMask.node [s2_34])])])])])])])

def k4N11_2_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_1 := (SMask.node [s3_0])
  let s3_2 := (SMask.node [s3_1])
  let s3_3 := (SMask.node [SMask.empty, s3_2])
  let s3_4 := (SMask.node [SMask.leaf, SMask.leaf])
  let s3_5 := (SMask.node [s3_4])
  let s3_6 := (SMask.node [s3_4, (SMask.node [SMask.leaf])])
  let s3_7 := (SMask.node [s3_5, s3_6])
  let s3_8 := (SMask.node [SMask.empty, s3_4])
  let s3_9 := (SMask.node [(SMask.node [s3_4, s3_4]), s3_5])
  let s3_10 := (SMask.node [(SMask.node [SMask.leaf])])
  let s3_11 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_12 := (SMask.node [SMask.empty, SMask.empty, s3_11])
  let s3_13 := (SMask.node [SMask.empty, s3_12])
  let s3_14 := (SMask.node [s3_8, s3_1])
  let s3_15 := (SMask.node [s3_4, s3_0])
  let s3_16 := (SMask.node [s3_0, s3_0])
  let s3_17 := (SMask.node [s3_15, s3_10, s3_12])
  let s3_18 := (SMask.node [SMask.empty, s3_0])
  let s3_19 := (SMask.node [s3_11])
  let s3_20 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_21 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_22 := (SMask.node [s3_11, SMask.empty, s3_20, s3_21])
  let s3_23 := (SMask.node [SMask.empty, s3_22])
  let s3_24 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_19]), s3_23])
  let s3_25 := (SMask.node [s3_16, s3_16])
  let s3_26 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_27 := (SMask.node [SMask.empty, s3_26])
  let s3_28 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_21])
  let s3_29 := (SMask.node [s3_26, s3_26])
  let s3_30 := (SMask.node [s3_27, s3_29])
  let s3_31 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_32 := (SMask.node [s3_26, s3_31, s3_26])
  let s3_33 := (SMask.node [SMask.empty, s3_31])
  let s3_34 := (SMask.node [s3_11, SMask.empty, s3_20])
  let s3_35 := (SMask.node [s3_18, (SMask.node [s3_26])])
  let s3_36 := (SMask.node [s3_26, s3_31])
  let s3_37 := (SMask.node [s3_18, s3_1, s3_36])
  let s3_38 := (SMask.node [s3_26, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])])
  let s3_39 := (SMask.node [SMask.empty, s3_33])
  let s3_40 := (SMask.node [s3_12, SMask.empty, s3_19])
  let s3_41 := (SMask.node [s3_26, SMask.empty, s3_20])
  let s3_42 := (SMask.node [(SMask.node [SMask.empty, s3_11]), s3_41])
  let s3_43 := (SMask.node [s3_42])
  let s3_44 := (SMask.node [s3_27, s3_36])
  let s3_45 := (SMask.node [(SMask.node [SMask.empty, s3_27]), s3_44])
  let s3_46 := (SMask.node [SMask.empty, s3_31, s3_11])
  let s3_47 := (SMask.node [s3_46, SMask.empty, s3_34])
  let s3_48 := (SMask.node [SMask.empty, SMask.empty, s3_20])
  let s3_49 := (SMask.node [s3_18])
  let s3_50 := (SMask.node [SMask.empty, SMask.empty, s3_20, s3_21])
  let s3_51 := (SMask.node [SMask.empty, SMask.empty, s3_50])
  let s3_52 := (SMask.node [SMask.empty, s3_28])
  let s3_53 := (SMask.node [SMask.empty, s3_51, s3_52])
  let s3_54 := (SMask.node [SMask.empty, s3_50])
  let s3_55 := (SMask.node [(SMask.node [SMask.empty, s3_19])])
  let s3_56 := (SMask.node [s3_46, SMask.empty, s3_22])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s3_3, (SMask.node [s3_2, s3_7])]), (SMask.node [(SMask.node [(SMask.node [s3_8, s3_5]), s3_7]), (SMask.node [s3_9, (SMask.node [s3_6, s3_10, s3_12]), s3_13])])]), (SMask.node [(SMask.node [(SMask.node [s3_14, (SMask.node [s3_1, s3_6])]), (SMask.node [(SMask.node [s3_15, s3_16]), s3_17, s3_13])]), (SMask.node [(SMask.node [s3_9, (SMask.node [s3_18, SMask.empty, s3_12]), s3_13]), (SMask.node [(SMask.node [s3_6, s3_10])]), s3_24]), (SMask.node [SMask.empty, s3_24])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s3_1, s3_1]), s3_2]), (SMask.node [s3_25, s3_17, s3_13]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_26]), s3_27])])]), (SMask.node [(SMask.node [(SMask.node [s3_16, s3_1]), (SMask.node [s3_16, SMask.empty, s3_12]), (SMask.node [s3_18, (SMask.node [s3_26, SMask.empty, s3_11])])]), (SMask.node [(SMask.node [s3_6]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_28])]), s3_24]), (SMask.node [(SMask.node [s3_30, (SMask.node [s3_29, s3_32, s3_27])]), (SMask.node [(SMask.node [s3_27, s3_32, s3_27]), (SMask.node [s3_33, SMask.empty, s3_34]), s3_23])])]), (SMask.node [(SMask.node [(SMask.node [s3_14, s3_2, s3_35]), (SMask.node [s3_37, SMask.empty, (SMask.node [s3_38, SMask.empty, s3_28])]), (SMask.node [s3_39, s3_40, (SMask.node [s3_27, (SMask.node [s3_31])])])]), SMask.empty, (SMask.node [(SMask.node [s3_39, s3_40, (SMask.node [s3_27, s3_41])]), SMask.empty, s3_43])]), (SMask.node [(SMask.node [s3_45, (SMask.node [s3_44, s3_47, (SMask.node [SMask.empty, s3_48])])]), (SMask.node [(SMask.node [SMask.empty, s3_47, s3_42]), SMask.empty, s3_43])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s3_3, (SMask.node [s3_25, s3_49])]), (SMask.node [(SMask.node [SMask.empty, s3_49, s3_35]), (SMask.node [SMask.empty, SMask.empty, s3_51]), s3_53]), (SMask.node [(SMask.node [s3_30, (SMask.node [s3_29, s3_36])]), (SMask.node [s3_44, (SMask.node [s3_33, SMask.empty, s3_48]), s3_54])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s3_1]), s3_2, s3_35]), (SMask.node [s3_37, SMask.empty, (SMask.node [s3_38, SMask.empty, s3_50])]), s3_53]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, s3_52]), SMask.empty, s3_55])]), (SMask.node [(SMask.node [s3_45, (SMask.node [s3_44, s3_56, s3_54])]), (SMask.node [(SMask.node [SMask.empty, s3_56, s3_54]), SMask.empty, s3_55])])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s3_39, s3_56, s3_52])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [s3_12, SMask.empty, s3_22]), s3_52])])])])])])])

def k4N11_2_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s4_1 := (SMask.node [s4_0])
  let s4_2 := (SMask.node [(SMask.node [SMask.leaf])])
  let s4_3 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [s4_1, s4_2])])])
  let s4_4 := (SMask.node [SMask.empty, s4_0])
  let s4_5 := (SMask.node [(SMask.node [s4_4, s4_1])])
  let s4_6 := (SMask.node [s4_0, (SMask.node [SMask.leaf])])
  let s4_7 := (SMask.node [s4_2])
  let s4_8 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_9 := (SMask.node [s4_8])
  let s4_10 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_9])])
  let s4_11 := (SMask.node [SMask.empty, SMask.empty, s4_10])
  let s4_12 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_13 := (SMask.node [s4_12])
  let s4_14 := (SMask.node [s4_13])
  let s4_15 := (SMask.node [SMask.empty, SMask.empty, s4_8])
  let s4_16 := (SMask.node [SMask.empty, s4_15])
  let s4_17 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_18 := (SMask.node [SMask.empty, s4_17])
  let s4_19 := (SMask.node [s4_18, (SMask.node [s4_17, s4_17])])
  let s4_20 := (SMask.node [s4_18, SMask.empty, s4_15])
  let s4_21 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s4_12]), (SMask.node [s4_17])])])
  let s4_22 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])])])
  let s4_23 := (SMask.node [s4_15, SMask.empty, s4_9])
  let s4_24 := (SMask.node [SMask.empty, s4_23])
  let s4_25 := (SMask.node [s4_24])
  let s4_26 := (SMask.node [s4_18])
  let s4_27 := (SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, s4_18]), s4_26])])
  let s4_28 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])])])])
  let s4_29 := (SMask.node [SMask.empty, s4_28])
  let s4_30 := (SMask.node [s4_29])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_3]), (SMask.node [s4_3, (SMask.node [s4_5, (SMask.node [(SMask.node [s4_6, s4_2]), s4_7])])])]), (SMask.node [(SMask.node [s4_3, (SMask.node [(SMask.node [(SMask.node [s4_4])]), (SMask.node [(SMask.node [s4_6]), s4_7])])]), (SMask.node [(SMask.node [s4_5]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])]), s4_2])])]), s4_11]), (SMask.node [SMask.empty, s4_11])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_14]), (SMask.node [s4_14])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_15]), s4_16])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_13]), s4_14])]), SMask.empty, s4_11]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [s4_19, s4_20, s4_16])]), (SMask.node [(SMask.node [SMask.empty, s4_20, s4_16]), SMask.empty, s4_10])])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [s4_21]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [s4_22])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, (SMask.node [s4_22, s4_23])]), SMask.empty, s4_25])]), (SMask.node [(SMask.node [s4_27]), (SMask.node [(SMask.node [SMask.empty, SMask.empty, s4_24]), SMask.empty, s4_25])])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_28]), s4_29]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [s4_19, s4_26])]), (SMask.node [(SMask.node [SMask.empty, s4_26])])])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [s4_21, SMask.empty, s4_28]), s4_29])]), (SMask.node [(SMask.node [s4_27, s4_29]), s4_30])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_29]), s4_30])])])])])

def k4N11Out_2 : List (List Tableau) :=
[
  [[[1, 2, 3, 4, 9, 10, 11], [5, 6, 7, 8]], [[1, 2, 3, 4, 8, 9, 10, 11], [5, 6, 7]]],
  [[[1, 2, 3, 4, 5, 10, 11], [6, 7, 8, 9]], [[1, 2, 3, 4, 5, 9, 10, 11], [6, 7, 8]]],
  [[[1, 2, 3, 7, 8, 9, 11], [4, 5, 6, 10]], [[1, 2, 3, 6, 7, 8, 9, 11], [4, 5, 10]]],
  [[[1, 2, 3, 4, 8, 9, 11], [5, 6, 7, 10]], [[1, 2, 3, 4, 7, 8, 9, 11], [5, 6, 10]]],
  [[[1, 2, 3, 4, 6, 10, 11], [5, 7, 8, 9]], [[1, 2, 3, 4, 6, 9, 10, 11], [5, 7, 8]]],
  [[[1, 2, 4, 7, 9], [3, 6, 8, 10, 11], [5]], [[1, 2, 4, 6, 9], [3, 7, 8, 10, 11], [5]]],
  [[[1, 3, 4, 7, 9], [2, 6, 8, 10, 11], [5]], [[1, 3, 4, 6, 9], [2, 7, 8, 10, 11], [5]]]
]

theorem k4N11_2_check :
    checkWordSYTRefine 7 k4N11_2_m0 [k4N11_2_m4, k4N11_2_m3, k4N11_2_m2, k4N11_2_m1] ((k4N11Cand.drop 135).take 88) k4N11Out_2 = true := by
  decide +kernel

theorem k4N11_2_refines :
    ClassRefines 4 11 ((k4N11Cand.drop 135).take 88) k4N11Out_2 :=
  classRefines_of_checkWordSYT 7 k4N11_2_m0 k4N11_2_m4 [k4N11_2_m3, k4N11_2_m2, k4N11_2_m1] k4N11_2_check

end SytHookConjectureRefutation.MaxLean
