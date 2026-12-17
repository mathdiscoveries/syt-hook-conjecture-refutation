/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
public import SytHookConjectureRefutation.MaxLeanSYTWord
import SytHookConjectureRefutation.MaxLeanK4N12_0 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N12_1_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_2 := (SMask.node [s0_0, s0_0, s0_1])
  let s0_3 := (SMask.node [s0_1])
  let s0_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_5 := (SMask.node [s0_0, s0_0, s0_4])
  let s0_6 := (SMask.node [s0_2, s0_5, s0_3])
  let s0_7 := (SMask.node [s0_4])
  let s0_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s0_9 := (SMask.node [s0_5, (SMask.node [s0_0, SMask.empty, s0_8]), s0_7])
  let s0_10 := (SMask.node [s0_4, s0_8])
  let s0_11 := (SMask.node [(SMask.node [s0_1, s0_4]), s0_10])
  let s0_12 := (SMask.node [s0_11, (SMask.node [s0_10])])
  let s0_13 := (SMask.node [(SMask.node [s0_6, s0_9, s0_11]), (SMask.node [s0_9]), s0_12])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), s0_2]), (SMask.node [s0_2, (SMask.node [s0_0, s0_0]), s0_3])]), (SMask.node [s0_6, (SMask.node [s0_5, (SMask.node [s0_0]), s0_7])])]), s0_13]), (SMask.node [s0_13, SMask.empty, (SMask.node [s0_12])])])])

def k4N12_1_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [s1_0, s1_0])
  let s1_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_3 := (SMask.node [s1_0, s1_0, s1_2])
  let s1_4 := (SMask.node [s1_2])
  let s1_5 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s1_6 := (SMask.node [s1_0, s1_5])
  let s1_7 := (SMask.node [s1_1, s1_6])
  let s1_8 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_9 := (SMask.node [s1_0, s1_0, s1_8])
  let s1_10 := (SMask.node [s1_8])
  let s1_11 := (SMask.node [(SMask.node [s1_3, s1_9, s1_4]), (SMask.node [s1_9, s1_6, s1_10])])
  let s1_12 := (SMask.node [s1_0, s1_5, s1_8])
  let s1_13 := (SMask.node [(SMask.node [s1_9, s1_12, s1_10]), (SMask.node [s1_12, SMask.empty, s1_10])])
  let s1_14 := (SMask.node [s1_8, s1_8])
  let s1_15 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s1_16 := (SMask.node [s1_15, s1_15])
  let s1_17 := (SMask.node [SMask.empty, s1_16])
  let s1_18 := (SMask.node [(SMask.node [s1_15, s1_8]), s1_10])
  let s1_19 := (SMask.node [(SMask.node [s1_11, s1_13, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s1_8]), s1_14]), (SMask.node [s1_14, s1_10])])]), (SMask.node [s1_13]), (SMask.node [(SMask.node [s1_17, s1_18]), (SMask.node [s1_18])])])
  let s1_20 := (SMask.node [s1_16, (SMask.node [s1_15])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.leaf]), (SMask.node [SMask.leaf, SMask.leaf])]), s1_1]), (SMask.node [s1_3, s1_1, s1_4])]), (SMask.node [(SMask.node [s1_1, s1_1]), s1_7])]), (SMask.node [s1_11, (SMask.node [s1_7, (SMask.node [s1_6])])])]), s1_19]), (SMask.node [s1_19, SMask.empty, (SMask.node [(SMask.node [(SMask.node [s1_17, s1_20]), (SMask.node [s1_20])])])])])])

def k4N12_1_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.empty, SMask.leaf])
  let s2_1 := (SMask.node [s2_0])
  let s2_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_3 := (SMask.node [s2_2, s2_2])
  let s2_4 := (SMask.node [SMask.leaf, SMask.leaf])
  let s2_5 := (SMask.node [(SMask.node [s2_0, s2_4]), s2_3])
  let s2_6 := (SMask.node [s2_3, s2_3])
  let s2_7 := (SMask.node [s2_4, s2_2])
  let s2_8 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_9 := (SMask.node [s2_2, s2_2, s2_8])
  let s2_10 := (SMask.node [s2_8])
  let s2_11 := (SMask.node [s2_9, s2_3, s2_10])
  let s2_12 := (SMask.node [s2_2])
  let s2_13 := (SMask.node [s2_3, s2_12])
  let s2_14 := (SMask.node [s2_6, s2_13])
  let s2_15 := (SMask.node [SMask.empty, s2_3])
  let s2_16 := (SMask.node [s2_9, s2_12, s2_10])
  let s2_17 := (SMask.node [(SMask.node [s2_9, s2_9, s2_10]), s2_16])
  let s2_18 := (SMask.node [s2_17, (SMask.node [s2_13])])
  let s2_19 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_20 := (SMask.node [(SMask.node [SMask.empty, s2_8]), (SMask.node [s2_8, s2_19])])
  let s2_21 := (SMask.node [s2_19, s2_19])
  let s2_22 := (SMask.node [s2_21])
  let s2_23 := (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s2_19])]), s2_20]), (SMask.node [s2_20, s2_22])])
  let s2_24 := (SMask.node [(SMask.node [s2_17, (SMask.node [(SMask.node [s2_9, (SMask.node [s2_2, SMask.empty, s2_19]), s2_10])])])])
  let s2_25 := (SMask.node [(SMask.node [SMask.empty, s2_21]), s2_22])
  let s2_26 := (SMask.node [(SMask.node [SMask.empty, s2_25]), (SMask.node [s2_25])])
  let s2_27 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [s2_19])])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_1])]), (SMask.node [(SMask.node [s2_1, s2_3]), (SMask.node [s2_3, (SMask.node [s2_2, (SMask.node [SMask.leaf])])])])]), (SMask.node [(SMask.node [s2_5, s2_6]), (SMask.node [(SMask.node [s2_7, s2_3]), (SMask.node [s2_7, (SMask.node [(SMask.node [SMask.leaf])])])])])]), (SMask.node [(SMask.node [(SMask.node [s2_5, s2_11]), s2_14]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_4, s2_4]), (SMask.node [s2_2, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])])]), s2_13]), (SMask.node [(SMask.node [(SMask.node [s2_4, (SMask.node [SMask.leaf])]), s2_12])])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_15, s2_11]), s2_14]), s2_18, s2_23]), s2_24, s2_26])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_15, s2_16]), s2_14]), s2_18, s2_23]), s2_24, s2_26]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_27]), (SMask.node [s2_27])])])])])])

def k4N12_1_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.empty, SMask.leaf])
  let s3_1 := (SMask.node [s3_0])
  let s3_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_3 := (SMask.node [s3_2])
  let s3_4 := (SMask.node [SMask.leaf, SMask.leaf])
  let s3_5 := (SMask.node [s3_4])
  let s3_6 := (SMask.node [(SMask.node [SMask.leaf])])
  let s3_7 := (SMask.node [(SMask.node [SMask.empty, s3_1])])
  let s3_8 := (SMask.node [s3_2, s3_2])
  let s3_9 := (SMask.node [(SMask.node [s3_0, s3_4]), s3_5])
  let s3_10 := (SMask.node [SMask.empty, s3_2])
  let s3_11 := (SMask.node [s3_10])
  let s3_12 := (SMask.node [(SMask.node [s3_4, (SMask.node [SMask.leaf])]), s3_6])
  let s3_13 := (SMask.node [s3_6])
  let s3_14 := (SMask.node [SMask.empty, s3_8])
  let s3_15 := (SMask.node [s3_8, s3_3])
  let s3_16 := (SMask.node [SMask.empty, s3_3])
  let s3_17 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s3_18 := (SMask.node [s3_2, s3_17])
  let s3_19 := (SMask.node [(SMask.node [SMask.empty, s3_18])])
  let s3_20 := (SMask.node [s3_10, s3_18])
  let s3_21 := (SMask.node [s3_20, (SMask.node [(SMask.node [SMask.empty, s3_17])])])
  let s3_22 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_23 := (SMask.node [s3_2, s3_2, s3_22])
  let s3_24 := (SMask.node [s3_22])
  let s3_25 := (SMask.node [s3_18])
  let s3_26 := (SMask.node [(SMask.node [s3_16, s3_25])])
  let s3_27 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_28 := (SMask.node [s3_27])
  let s3_29 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s3_27])]), (SMask.node [(SMask.node [SMask.empty, s3_22]), s3_28])])
  let s3_30 := (SMask.node [(SMask.node [SMask.empty, s3_28])])
  let s3_31 := (SMask.node [(SMask.node [SMask.empty, s3_29]), (SMask.node [s3_29, s3_30])])
  let s3_32 := (SMask.node [s3_14, (SMask.node [s3_23, s3_3, s3_24])])
  let s3_33 := (SMask.node [s3_2, s3_17, s3_22])
  let s3_34 := (SMask.node [(SMask.node [(SMask.node [s3_32, (SMask.node [(SMask.node [s3_8, s3_18]), s3_25])]), (SMask.node [(SMask.node [(SMask.node [s3_23, s3_33, s3_24]), (SMask.node [s3_33, SMask.empty, s3_24])])])])])
  let s3_35 := (SMask.node [SMask.empty, s3_30])
  let s3_36 := (SMask.node [(SMask.node [SMask.empty, s3_35]), (SMask.node [s3_35])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [(SMask.node [s3_1, s3_3]), (SMask.node [s3_5, s3_6])])])]), (SMask.node [(SMask.node [s3_7, (SMask.node [(SMask.node [s3_1, s3_8]), (SMask.node [(SMask.node [s3_4, s3_2]), s3_6])])]), (SMask.node [(SMask.node [s3_9, s3_11]), (SMask.node [s3_12, s3_13])])])]), (SMask.node [(SMask.node [(SMask.node [s3_7, (SMask.node [s3_14, s3_15])]), (SMask.node [(SMask.node [s3_16, s3_15]), (SMask.node [(SMask.node [s3_1, s3_18]), s3_13])])]), (SMask.node [(SMask.node [(SMask.node [s3_9]), s3_19]), (SMask.node [(SMask.node [s3_12])])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_10]), s3_11])]), (SMask.node [(SMask.node [s3_14, s3_20]), s3_21])]), (SMask.node [(SMask.node [(SMask.node [s3_14, (SMask.node [s3_23, s3_18, s3_24])]), s3_21]), s3_26]), s3_31]), s3_34, s3_36])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [s3_16]), s3_19])]), (SMask.node [(SMask.node [s3_32, s3_21]), s3_26]), s3_31]), s3_34, s3_36])])])])

def k4N12_1_m4 : SMask :=
  let s4_0 := (SMask.node [(SMask.node [SMask.empty, SMask.leaf])])
  let s4_1 := (SMask.node [(SMask.node [SMask.leaf])])
  let s4_2 := (SMask.node [s4_1])
  let s4_3 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [(SMask.node [s4_0]), s4_2])])])
  let s4_4 := (SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_0])])])
  let s4_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_6 := (SMask.node [s4_5])
  let s4_7 := (SMask.node [(SMask.node [SMask.empty, s4_6])])
  let s4_8 := (SMask.node [SMask.empty, s4_7])
  let s4_9 := (SMask.node [s4_8])
  let s4_10 := (SMask.node [SMask.empty, s4_5])
  let s4_11 := (SMask.node [s4_10])
  let s4_12 := (SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, s4_10]), s4_11])])
  let s4_13 := (SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])])])])])
  let s4_14 := (SMask.node [(SMask.node [SMask.empty, s4_13]), (SMask.node [s4_13])])
  let s4_15 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_16 := (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s4_7, s4_7])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s4_5, s4_5])]), (SMask.node [(SMask.node [s4_5, s4_5, s4_15]), s4_6, (SMask.node [s4_15])])]), (SMask.node [(SMask.node [s4_10, s4_6])])])])])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_3]), (SMask.node [s4_3, (SMask.node [s4_4, (SMask.node [(SMask.node [(SMask.node [s4_0, s4_1])]), (SMask.node [s4_2])])])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_8]), s4_9]), (SMask.node [(SMask.node [s4_4]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_1])])])])])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s4_12, (SMask.node [(SMask.node [SMask.empty, s4_11])])])]), (SMask.node [(SMask.node [s4_12]), s4_9]), s4_14]), s4_16])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s4_9]), s4_14]), s4_16])])])])

def k4N12Out_1 : List (List Tableau) :=
[
  [[[1, 3, 5, 7, 8, 10, 11], [2, 4, 6, 9, 12]], [[1, 2, 5, 7, 8, 10, 11], [3, 4, 6, 9, 12]]],
  [[[1, 3, 5, 7, 8, 10, 12], [2, 4, 6, 9, 11]], [[1, 2, 5, 7, 8, 10, 12], [3, 4, 6, 9, 11]]],
  [[[1, 2, 4, 5, 8, 10], [3, 6, 7, 9, 11, 12]], [[1, 2, 4, 5, 7, 10], [3, 6, 8, 9, 11, 12]]]
]

theorem k4N12_1_check :
    checkWordSYTRefine 8 k4N12_1_m0 [k4N12_1_m4, k4N12_1_m3, k4N12_1_m2, k4N12_1_m1] ((k4N12Cand.drop 55).take 55) k4N12Out_1 = true := by
  decide +kernel

theorem k4N12_1_refines :
    ClassRefines 4 12 ((k4N12Cand.drop 55).take 55) k4N12Out_1 :=
  classRefines_of_checkWordSYT 8 k4N12_1_m0 k4N12_1_m4 [k4N12_1_m3, k4N12_1_m2, k4N12_1_m1] k4N12_1_check

end SytHookConjectureRefutation.MaxLean
