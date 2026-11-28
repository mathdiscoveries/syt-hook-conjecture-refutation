/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
public import SytHookConjectureRefutation.MaxLeanSYTWord
import SytHookConjectureRefutation.MaxLeanK4N9_2 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N9_3_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [s0_0, (SMask.node [SMask.leaf]), (SMask.node [SMask.leaf])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), s0_1]), (SMask.node [s0_1, SMask.empty, (SMask.node [(SMask.node [SMask.leaf])])])])])

def k4N9_3_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_2 := (SMask.node [s1_1, s1_0, (SMask.node [SMask.leaf])])
  let s1_3 := (SMask.node [(SMask.node [SMask.leaf])])
  let s1_4 := (SMask.node [s1_2, (SMask.node [s1_0]), s1_3])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s1_0, s1_1]), s1_2]), s1_4]), (SMask.node [s1_4, SMask.empty, (SMask.node [s1_3])])])])

def k4N9_3_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s2_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_2 := (SMask.node [s2_1, s2_0, (SMask.node [SMask.leaf])])
  let s2_3 := (SMask.node [s2_0, (SMask.node [SMask.leaf])])
  let s2_4 := (SMask.node [(SMask.node [SMask.leaf])])
  let s2_5 := (SMask.node [s2_2, s2_3, s2_4])
  let s2_6 := (SMask.node [s2_4])
  let s2_7 := (SMask.node [s2_5, (SMask.node [s2_3]), s2_6])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_0, s2_1]), s2_2]), s2_5]), s2_7]), (SMask.node [s2_7, SMask.empty, (SMask.node [s2_6])])])])

def k4N9_3_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s3_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_2 := (SMask.node [s3_1, s3_0, (SMask.node [SMask.leaf])])
  let s3_3 := (SMask.node [s3_0, s3_0])
  let s3_4 := (SMask.node [(SMask.node [SMask.leaf])])
  let s3_5 := (SMask.node [s3_2, s3_3, s3_4])
  let s3_6 := (SMask.node [s3_3, (SMask.node [s3_0])])
  let s3_7 := (SMask.node [s3_4])
  let s3_8 := (SMask.node [s3_5, s3_6, s3_7])
  let s3_9 := (SMask.node [s3_7])
  let s3_10 := (SMask.node [s3_8, (SMask.node [s3_6]), s3_9])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s3_0, s3_1]), s3_2]), s3_5]), s3_8]), s3_10]), (SMask.node [s3_10, SMask.empty, (SMask.node [s3_9])])])])

def k4N9_3_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_1 := (SMask.node [SMask.leaf, SMask.leaf])
  let s4_2 := (SMask.node [s4_0, s4_1, (SMask.node [SMask.leaf])])
  let s4_3 := (SMask.node [s4_1, s4_1])
  let s4_4 := (SMask.node [(SMask.node [SMask.leaf])])
  let s4_5 := (SMask.node [s4_2, s4_3, s4_4])
  let s4_6 := (SMask.node [s4_1, (SMask.node [SMask.leaf])])
  let s4_7 := (SMask.node [s4_3, s4_6])
  let s4_8 := (SMask.node [s4_4])
  let s4_9 := (SMask.node [s4_5, s4_7, s4_8])
  let s4_10 := (SMask.node [s4_7, (SMask.node [s4_6])])
  let s4_11 := (SMask.node [s4_8])
  let s4_12 := (SMask.node [s4_9, s4_10, s4_11])
  let s4_13 := (SMask.node [s4_11])
  let s4_14 := (SMask.node [s4_12, (SMask.node [s4_10]), s4_13])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.leaf]), s4_0]), s4_2]), s4_5]), s4_9]), s4_12]), s4_14]), (SMask.node [s4_14, SMask.empty, (SMask.node [s4_13])])])])

def k4N9Out_3 : List (List Tableau) :=
[
  [[[1, 2, 3, 4, 6, 7, 8, 9], [5]], [[1, 2, 3, 4, 5, 7, 8, 9], [6]]],
  [[[1, 2, 3, 7, 8, 9], [4, 5, 6]], [[1, 2, 3, 6, 7, 8, 9], [4, 5]]],
  [[[1, 2, 3, 4, 9], [5, 6, 7, 8]], [[1, 2, 3, 4, 8, 9], [5, 6, 7]], [[1, 2, 3, 4, 7, 8, 9], [5, 6]], [[1, 2, 3, 4, 5], [6, 7, 8, 9]], [[1, 2, 3, 4, 5, 9], [6, 7, 8]], [[1, 2, 3, 4, 5, 8, 9], [6, 7]]],
  [[[1, 2, 3, 5, 6, 7, 8], [4, 9]], [[1, 2, 3, 4, 6, 7, 8], [5, 9]]],
  [[[1, 2, 3, 7, 8], [4, 5, 6, 9]], [[1, 2, 3, 6, 7, 8], [4, 5, 9]], [[1, 2, 3, 4, 8], [5, 6, 7, 9]], [[1, 2, 3, 4, 7, 8], [5, 6, 9]]],
  [[[1, 2, 3, 5, 6, 7, 8], [4], [9]], [[1, 2, 3, 4, 6, 7, 8], [5], [9]]],
  [[[1, 2, 3, 5, 9], [4, 6, 7, 8]], [[1, 2, 3, 5, 8, 9], [4, 6, 7]], [[1, 2, 3, 5, 7, 8, 9], [4, 6]], [[1, 2, 3, 4, 6], [5, 7, 8, 9]], [[1, 2, 3, 4, 6, 9], [5, 7, 8]], [[1, 2, 3, 4, 6, 8, 9], [5, 7]]],
  [[[1, 2, 3, 4, 6, 8], [5, 7, 9]], [[1, 2, 3, 4, 6, 7], [5, 8, 9]]],
  [[[1, 3, 4, 5, 7, 8, 9], [2, 6]], [[1, 3, 4, 5, 6, 8, 9], [2, 7]]],
  [[[1, 3, 4, 6, 7, 8], [2, 5, 9]], [[1, 3, 4, 5, 7, 8], [2, 6, 9]]],
  [[[1, 3, 4, 5, 9], [2, 6, 7, 8]], [[1, 3, 4, 5, 8, 9], [2, 6, 7]], [[1, 3, 4, 5, 6], [2, 7, 8, 9]], [[1, 3, 4, 5, 6, 9], [2, 7, 8]]],
  [[[1, 3, 5, 7, 8, 9], [2, 4, 6]], [[1, 2, 5, 7, 8, 9], [3, 4, 6]]],
  [[[1, 3, 5, 6, 8, 9], [2, 4, 7]], [[1, 3, 5, 6, 7, 9], [2, 4, 8]], [[1, 2, 5, 6, 8, 9], [3, 4, 7]], [[1, 2, 5, 6, 7, 9], [3, 4, 8]], [[1, 2, 4, 5, 7, 8, 9], [3, 6]], [[1, 2, 4, 5, 6, 8, 9], [3, 7]], [[1, 2, 4, 5, 6, 7, 9], [3, 8]]],
  [[[1, 3, 5, 7, 9], [2, 4, 6, 8]], [[1, 3, 5, 7, 8], [2, 4, 6, 9]], [[1, 3, 5, 6, 9], [2, 4, 7, 8]], [[1, 3, 5, 6, 8], [2, 4, 7, 9]], [[1, 3, 5, 6, 7], [2, 4, 8, 9]], [[1, 3, 4, 7, 9], [2, 5, 6, 8]], [[1, 3, 4, 7, 8], [2, 5, 6, 9]], [[1, 3, 4, 6, 9], [2, 5, 7, 8]], [[1, 3, 4, 6, 8], [2, 5, 7, 9]], [[1, 3, 4, 6, 8, 9], [2, 5, 7]], [[1, 3, 4, 6, 7], [2, 5, 8, 9]], [[1, 3, 4, 6, 7, 9], [2, 5, 8]], [[1, 3, 4, 5, 8], [2, 6, 7, 9]], [[1, 3, 4, 5, 7], [2, 6, 8, 9]], [[1, 3, 4, 5, 7, 9], [2, 6, 8]], [[1, 2, 5, 7, 9], [3, 4, 6, 8]], [[1, 2, 5, 7, 8], [3, 4, 6, 9]], [[1, 2, 5, 6, 9], [3, 4, 7, 8]], [[1, 2, 5, 6, 8], [3, 4, 7, 9]], [[1, 2, 5, 6, 7], [3, 4, 8, 9]], [[1, 2, 4, 7, 9], [3, 5, 6, 8]], [[1, 2, 4, 7, 8], [3, 5, 6, 9]], [[1, 2, 4, 6, 9], [3, 5, 7, 8]], [[1, 2, 4, 6, 8], [3, 5, 7, 9]], [[1, 2, 4, 6, 8, 9], [3, 5, 7]], [[1, 2, 4, 6, 7], [3, 5, 8, 9]], [[1, 2, 4, 6, 7, 9], [3, 5, 8]], [[1, 2, 4, 6, 7, 8], [3, 5, 9]], [[1, 2, 4, 5, 9], [3, 6, 7, 8]], [[1, 2, 4, 5, 8], [3, 6, 7, 9]], [[1, 2, 4, 5, 8, 9], [3, 6, 7]], [[1, 2, 4, 5, 7], [3, 6, 8, 9]], [[1, 2, 4, 5, 7, 9], [3, 6, 8]], [[1, 2, 4, 5, 7, 8], [3, 6, 9]], [[1, 2, 4, 5, 6], [3, 7, 8, 9]], [[1, 2, 4, 5, 6, 9], [3, 7, 8]], [[1, 2, 4, 5, 6, 8], [3, 7, 9]], [[1, 2, 3, 7, 9], [4, 5, 6, 8]], [[1, 2, 3, 6, 9], [4, 5, 7, 8]], [[1, 2, 3, 6, 8], [4, 5, 7, 9]], [[1, 2, 3, 6, 8, 9], [4, 5, 7]], [[1, 2, 3, 6, 7], [4, 5, 8, 9]], [[1, 2, 3, 6, 7, 9], [4, 5, 8]], [[1, 2, 3, 5, 8], [4, 6, 7, 9]], [[1, 2, 3, 5, 7], [4, 6, 8, 9]], [[1, 2, 3, 5, 7, 9], [4, 6, 8]], [[1, 2, 3, 5, 7, 8], [4, 6, 9]], [[1, 2, 3, 5, 6], [4, 7, 8, 9]], [[1, 2, 3, 5, 6, 9], [4, 7, 8]], [[1, 2, 3, 5, 6, 8], [4, 7, 9]], [[1, 2, 3, 5, 6, 8, 9], [4, 7]], [[1, 2, 3, 5, 6, 7], [4, 8, 9]], [[1, 2, 3, 5, 6, 7, 9], [4, 8]], [[1, 2, 3, 4, 7], [5, 6, 8, 9]], [[1, 2, 3, 4, 7, 9], [5, 6, 8]], [[1, 2, 3, 4, 6, 7, 9], [5, 8]]],
  [[[1, 2, 3, 5, 6, 7, 9], [4], [8]], [[1, 2, 3, 4, 6, 7, 9], [5], [8]]],
  [[[1, 2, 3, 5, 7, 8, 9], [4], [6]], [[1, 2, 3, 4, 6, 8, 9], [5], [7]]],
  [[[1, 3, 4, 5, 7, 8, 9], [2], [6]], [[1, 3, 4, 5, 6, 8, 9], [2], [7]]],
  [[[1, 2, 4, 5, 7, 8, 9], [3], [6]], [[1, 2, 4, 5, 6, 8, 9], [3], [7]]]
]

set_option maxRecDepth 20000 in
theorem k4N9_3_check :
    checkWordSYTRefine 5 k4N9_3_m0 [k4N9_3_m4, k4N9_3_m3, k4N9_3_m2, k4N9_3_m1] ((k4N9Cand.drop 14).take 3) k4N9Out_3 = true := by
  decide +kernel

theorem k4N9_3_refines :
    ClassRefines 4 9 ((k4N9Cand.drop 14).take 3) k4N9Out_3 :=
  classRefines_of_checkWordSYT 5 k4N9_3_m0 k4N9_3_m4 [k4N9_3_m3, k4N9_3_m2, k4N9_3_m1] k4N9_3_check

end SytHookConjectureRefutation.MaxLean
