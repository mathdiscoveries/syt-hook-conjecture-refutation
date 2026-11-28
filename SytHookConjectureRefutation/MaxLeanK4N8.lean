/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
public import SytHookConjectureRefutation.MaxLeanSYTWord
import SytHookConjectureRefutation.MaxLeanK4TriplesC -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N8_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), (SMask.node [s0_0, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])])])])

def k4N8_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_2 := (SMask.node [s1_0, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), s1_1])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s1_0]), s1_2]), (SMask.node [s1_2, SMask.empty, (SMask.node [s1_1, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])

def k4N8_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_2 := (SMask.node [s2_0, s2_0, s2_1])
  let s2_3 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_5 := (SMask.node [s2_1, s2_3, SMask.empty, s2_4])
  let s2_6 := (SMask.node [s2_2, (SMask.node [s2_0, SMask.empty, s2_3]), s2_5])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s2_0]), s2_2]), s2_6]), (SMask.node [s2_6, SMask.empty, (SMask.node [s2_5, SMask.empty, SMask.empty, (SMask.node [s2_4, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])

def k4N8_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_2 := (SMask.node [s3_0, s3_0, s3_1])
  let s3_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_4 := (SMask.node [s3_0, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), s3_3])
  let s3_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_6 := (SMask.node [s3_1, s3_3, SMask.empty, s3_5])
  let s3_7 := (SMask.node [s3_2, s3_4, s3_6])
  let s3_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_9 := (SMask.node [s3_3, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf]), s3_8])
  let s3_10 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_11 := (SMask.node [s3_5, s3_8, SMask.empty, SMask.empty, s3_10])
  let s3_12 := (SMask.node [s3_6, s3_9, SMask.empty, s3_11])
  let s3_13 := (SMask.node [s3_7, (SMask.node [s3_4, SMask.empty, s3_9]), s3_12])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s3_0]), s3_2]), s3_7]), s3_13]), (SMask.node [s3_13, SMask.empty, (SMask.node [s3_12, SMask.empty, SMask.empty, (SMask.node [s3_11, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s3_10, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])

def k4N8_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_2 := (SMask.node [s4_0, s4_0, s4_1])
  let s4_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_4 := (SMask.node [s4_0, s4_0, s4_3])
  let s4_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s4_6 := (SMask.node [s4_1, s4_3, SMask.empty, s4_5])
  let s4_7 := (SMask.node [s4_2, s4_4, s4_6])
  let s4_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s4_9 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_10 := (SMask.node [s4_3, s4_8, s4_1, s4_9])
  let s4_11 := (SMask.node [s4_4, (SMask.node [s4_0, SMask.empty, s4_8]), s4_10])
  let s4_12 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_13 := (SMask.node [s4_5, s4_9, SMask.empty, SMask.empty, s4_12])
  let s4_14 := (SMask.node [s4_6, s4_10, SMask.empty, s4_13])
  let s4_15 := (SMask.node [s4_7, s4_11, s4_14])
  let s4_16 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s4_17 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s4_18 := (SMask.node [s4_9, SMask.empty, s4_16, SMask.empty, s4_17])
  let s4_19 := (SMask.node [s4_10, SMask.empty, (SMask.node [s4_1, SMask.empty, SMask.empty, s4_16]), s4_18])
  let s4_20 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_21 := (SMask.node [s4_12, s4_17, SMask.empty, SMask.empty, SMask.empty, s4_20])
  let s4_22 := (SMask.node [s4_13, s4_18, SMask.empty, SMask.empty, s4_21])
  let s4_23 := (SMask.node [s4_14, s4_19, SMask.empty, s4_22])
  let s4_24 := (SMask.node [s4_15, (SMask.node [s4_11, SMask.empty, s4_19]), s4_23])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.leaf]), s4_0]), s4_2]), s4_7]), s4_15]), s4_24]), (SMask.node [s4_24, SMask.empty, (SMask.node [s4_23, SMask.empty, SMask.empty, (SMask.node [s4_22, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_21, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_20, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf])])])])])])])])

theorem k4N8_masked_check :
    checkWordSYTRefine 4 k4N8_m0 [k4N8_m4, k4N8_m3, k4N8_m2, k4N8_m1] k4N8Cand k4N8Cover = true := by
  decide +kernel

theorem k4_cover_8 : CollidingCover 4 8 k4N8Cover := by
  have hcand : CollidingCover 4 8 k4N8Cand := by
    have h := collidingCover_partitionByDk (by omega) (collidingCover_allSYT 4 8)
    simpa [k4N8Cand] using h
  exact collidingCover_of_classRefines hcand
    (classRefines_of_checkWordSYT 4 k4N8_m0 k4N8_m4 [k4N8_m3, k4N8_m2, k4N8_m1] k4N8_masked_check)

end SytHookConjectureRefutation.MaxLean
