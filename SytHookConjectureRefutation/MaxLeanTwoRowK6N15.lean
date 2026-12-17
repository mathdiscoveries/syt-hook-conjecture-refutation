/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowMasked
public import SytHookConjectureRefutation.MaxLeanTwoRowK6Data
import SytHookConjectureRefutation.MaxLeanTwoRowK6N14 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def tr6N15_m0 : BMask :=
  let s0_0 := (BMask.node BMask.leaf BMask.leaf)
  let s0_1 := (BMask.node s0_0 s0_0)
  let s0_2 := (BMask.node s0_1 s0_1)
  let s0_3 := (BMask.node s0_0 (BMask.node BMask.leaf BMask.empty))
  let s0_4 := (BMask.node s0_1 s0_3)
  let s0_5 := (BMask.node s0_2 s0_4)
  let s0_6 := (BMask.node s0_4 (BMask.node s0_3 BMask.empty))
  let s0_7 := (BMask.node s0_5 s0_6)
  let s0_8 := (BMask.node s0_7 (BMask.node s0_6 BMask.empty))
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s0_2 s0_2) s0_5) s0_7) s0_8) (BMask.node s0_8 BMask.empty)) BMask.empty)

def tr6N15_m1 : BMask :=
  let s1_0 := (BMask.node BMask.leaf BMask.leaf)
  let s1_1 := (BMask.node s1_0 s1_0)
  let s1_2 := (BMask.node s1_1 s1_1)
  let s1_3 := (BMask.node s1_2 s1_2)
  let s1_4 := (BMask.node s1_1 (BMask.node s1_0 BMask.empty))
  let s1_5 := (BMask.node s1_2 s1_4)
  let s1_6 := (BMask.node s1_3 s1_5)
  let s1_7 := (BMask.node s1_5 (BMask.node s1_4 BMask.empty))
  let s1_8 := (BMask.node s1_6 s1_7)
  let s1_9 := (BMask.node s1_8 (BMask.node s1_7 BMask.empty))
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s1_3 s1_3) s1_6) s1_8) s1_9) (BMask.node s1_9 BMask.empty)) BMask.empty)

def tr6N15_m2 : BMask :=
  let s2_0 := (BMask.node BMask.leaf BMask.leaf)
  let s2_1 := (BMask.node s2_0 s2_0)
  let s2_2 := (BMask.node s2_1 s2_1)
  let s2_3 := (BMask.node s2_2 s2_2)
  let s2_4 := (BMask.node s2_0 (BMask.node BMask.leaf BMask.empty))
  let s2_5 := (BMask.node s2_1 s2_4)
  let s2_6 := (BMask.node s2_2 s2_5)
  let s2_7 := (BMask.node s2_3 s2_6)
  let s2_8 := (BMask.node s2_5 (BMask.node s2_4 BMask.empty))
  let s2_9 := (BMask.node s2_6 s2_8)
  let s2_10 := (BMask.node s2_7 s2_9)
  let s2_11 := (BMask.node s2_9 (BMask.node s2_8 BMask.empty))
  let s2_12 := (BMask.node s2_10 s2_11)
  let s2_13 := (BMask.node s2_12 (BMask.node s2_11 BMask.empty))
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s2_3 s2_3) s2_7) s2_10) s2_12) s2_13) (BMask.node s2_13 BMask.empty)) BMask.empty)

def tr6N15_m3 : BMask :=
  let s3_0 := (BMask.node BMask.leaf BMask.leaf)
  let s3_1 := (BMask.node s3_0 s3_0)
  let s3_2 := (BMask.node s3_1 s3_1)
  let s3_3 := (BMask.node s3_2 s3_2)
  let s3_4 := (BMask.node s3_3 s3_3)
  let s3_5 := (BMask.node s3_1 (BMask.node s3_0 BMask.empty))
  let s3_6 := (BMask.node s3_2 s3_5)
  let s3_7 := (BMask.node s3_3 s3_6)
  let s3_8 := (BMask.node s3_4 s3_7)
  let s3_9 := (BMask.node s3_6 (BMask.node s3_5 BMask.empty))
  let s3_10 := (BMask.node s3_7 s3_9)
  let s3_11 := (BMask.node s3_8 s3_10)
  let s3_12 := (BMask.node s3_10 (BMask.node s3_9 BMask.empty))
  let s3_13 := (BMask.node s3_11 s3_12)
  let s3_14 := (BMask.node s3_13 (BMask.node s3_12 BMask.empty))
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s3_4 s3_4) s3_8) s3_11) s3_13) s3_14) (BMask.node s3_14 BMask.empty)) BMask.empty)

def tr6N15_m4 : BMask :=
  let s4_0 := (BMask.node BMask.leaf BMask.leaf)
  let s4_1 := (BMask.node s4_0 s4_0)
  let s4_2 := (BMask.node s4_1 (BMask.node s4_0 BMask.empty))
  let s4_3 := (BMask.node s4_2 s4_2)
  let s4_4 := (BMask.node s4_1 s4_1)
  let s4_5 := (BMask.node s4_4 s4_4)
  let s4_6 := (BMask.node s4_5 s4_5)
  let s4_7 := (BMask.node s4_0 (BMask.node BMask.leaf BMask.empty))
  let s4_8 := (BMask.node s4_1 s4_7)
  let s4_9 := (BMask.node s4_4 s4_8)
  let s4_10 := (BMask.node s4_5 s4_9)
  let s4_11 := (BMask.node s4_6 s4_10)
  let s4_12 := (BMask.node s4_8 (BMask.node s4_7 BMask.empty))
  let s4_13 := (BMask.node s4_9 s4_12)
  let s4_14 := (BMask.node s4_10 s4_13)
  let s4_15 := (BMask.node s4_11 s4_14)
  let s4_16 := (BMask.node s4_13 (BMask.node s4_12 BMask.empty))
  let s4_17 := (BMask.node s4_14 s4_16)
  let s4_18 := (BMask.node s4_15 s4_17)
  let s4_19 := (BMask.node s4_17 (BMask.node s4_16 BMask.empty))
  let s4_20 := (BMask.node s4_18 s4_19)
  let s4_21 := (BMask.node s4_19 BMask.empty)
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s4_3 (BMask.node s4_4 (BMask.node s4_1 BMask.empty))) s4_6) s4_11) s4_15) s4_18) s4_20) (BMask.node s4_20 s4_21)) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s4_3 s4_5) s4_10) s4_14) s4_17) s4_19) s4_21) BMask.empty)) BMask.empty)

def tr6N15_m5 : BMask :=
  let s5_0 := (BMask.node BMask.leaf BMask.leaf)
  let s5_1 := (BMask.node s5_0 BMask.empty)
  let s5_2 := (BMask.node s5_1 BMask.empty)
  let s5_3 := (BMask.node s5_2 BMask.empty)
  let s5_4 := (BMask.node s5_0 s5_0)
  let s5_5 := (BMask.node s5_4 s5_1)
  let s5_6 := (BMask.node s5_5 BMask.empty)
  let s5_7 := (BMask.node s5_1 s5_4)
  let s5_8 := (BMask.node s5_2 s5_7)
  let s5_9 := (BMask.node BMask.empty s5_0)
  let s5_10 := (BMask.node s5_9 s5_1)
  let s5_11 := (BMask.node s5_10 s5_10)
  let s5_12 := (BMask.node s5_9 s5_4)
  let s5_13 := (BMask.node s5_4 BMask.empty)
  let s5_14 := (BMask.node s5_12 s5_13)
  let s5_15 := (BMask.node s5_4 s5_4)
  let s5_16 := (BMask.node s5_15 s5_13)
  let s5_17 := (BMask.node s5_10 BMask.empty)
  let s5_18 := (BMask.node s5_12 s5_15)
  let s5_19 := (BMask.node s5_5 s5_5)
  let s5_20 := (BMask.node BMask.empty s5_5)
  let s5_21 := (BMask.node s5_15 (BMask.node s5_9 BMask.empty))
  let s5_22 := (BMask.node s5_15 s5_15)
  let s5_23 := (BMask.node s5_18 s5_22)
  let s5_24 := (BMask.node BMask.leaf BMask.empty)
  let s5_25 := (BMask.node s5_0 s5_24)
  let s5_26 := (BMask.node s5_9 s5_25)
  let s5_27 := (BMask.node s5_4 s5_25)
  let s5_28 := (BMask.node s5_27 s5_5)
  let s5_29 := (BMask.node s5_10 s5_5)
  let s5_30 := (BMask.node s5_12 s5_27)
  let s5_31 := (BMask.node s5_15 s5_5)
  let s5_32 := (BMask.node (BMask.node BMask.empty s5_24) BMask.empty)
  let s5_33 := (BMask.node s5_26 s5_32)
  let s5_34 := (BMask.node s5_31 s5_6)
  let s5_35 := (BMask.node s5_15 s5_7)
  let s5_36 := (BMask.node s5_22 s5_31)
  let s5_37 := (BMask.node s5_18 s5_31)
  let s5_38 := (BMask.node (BMask.node s5_29 s5_22) s5_37)
  let s5_39 := (BMask.node s5_15 s5_27)
  let s5_40 := (BMask.node s5_12 s5_5)
  let s5_41 := (BMask.node s5_18 s5_40)
  let s5_42 := (BMask.node s5_40 s5_17)
  let s5_43 := (BMask.node s5_31 s5_17)
  let s5_44 := (BMask.node s5_43 BMask.empty)
  let s5_45 := (BMask.node BMask.empty s5_2)
  let s5_46 := (BMask.node (BMask.node s5_22 s5_22) s5_36)
  let s5_47 := (BMask.node s5_37 s5_34)
  let s5_48 := (BMask.node (BMask.node (BMask.node s5_20 s5_22) s5_37) s5_47)
  let s5_49 := (BMask.node s5_26 s5_5)
  let s5_50 := (BMask.node s5_40 s5_6)
  let s5_51 := (BMask.node s5_42 BMask.empty)
  let s5_52 := (BMask.node s5_24 BMask.empty)
  let s5_53 := (BMask.node s5_15 (BMask.node s5_4 s5_52))
  let s5_54 := (BMask.node s5_36 s5_34)
  let s5_55 := (BMask.node s5_50 BMask.empty)
  let s5_56 := (BMask.node s5_54 s5_55)
  let s5_57 := (BMask.node s5_9 s5_52)
  let s5_58 := (BMask.node s5_15 s5_57)
  let s5_59 := (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s5_21) (BMask.node s5_39 s5_33)) (BMask.node (BMask.node s5_30 s5_53) s5_42)) (BMask.node (BMask.node s5_37 s5_42) s5_55)) (BMask.node (BMask.node s5_47 s5_55) BMask.empty)) BMask.empty)
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s5_3 BMask.empty)) (BMask.node (BMask.node s5_6 s5_3) (BMask.node BMask.empty s5_8))) (BMask.node (BMask.node (BMask.node s5_11 s5_14) (BMask.node s5_16 (BMask.node (BMask.node s5_1 s5_9) s5_7))) (BMask.node (BMask.node s5_17 s5_18) (BMask.node s5_6 s5_19)))) (BMask.node (BMask.node (BMask.node (BMask.node s5_20 s5_21) s5_23) (BMask.node (BMask.node (BMask.node s5_10 s5_15) s5_22) (BMask.node (BMask.node s5_15 s5_26) s5_28))) (BMask.node (BMask.node (BMask.node s5_29 s5_18) (BMask.node s5_30 s5_28)) (BMask.node (BMask.node s5_31 s5_33) s5_34)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s5_16) (BMask.node s5_19 s5_35)) (BMask.node s5_23 s5_36)) (BMask.node s5_38 (BMask.node (BMask.node s5_39 s5_14) s5_34))) (BMask.node (BMask.node s5_38 (BMask.node s5_41 s5_34)) (BMask.node (BMask.node (BMask.node s5_31 s5_31) s5_42) s5_44)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s5_45 s5_21) (BMask.node s5_22 s5_18)) (BMask.node s5_23 s5_37)) (BMask.node s5_46 s5_47)) (BMask.node s5_48 (BMask.node (BMask.node (BMask.node s5_40 s5_40) s5_42) s5_44))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s5_29 s5_16) (BMask.node s5_30 s5_49)) (BMask.node s5_41 s5_50)) (BMask.node (BMask.node s5_36 s5_43) s5_51)) (BMask.node (BMask.node (BMask.node (BMask.node s5_29 s5_53) s5_42) s5_51) BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s5_5 s5_10) (BMask.node s5_5 s5_2)) (BMask.node s5_31 s5_35)) s5_46) (BMask.node (BMask.node (BMask.node s5_40 s5_22) s5_36) s5_47)) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s5_5 s5_15) s5_22) s5_36) s5_54) s5_56)) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s5_19 s5_16) s5_36) s5_54) s5_56) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s5_13) s5_58) s5_42) s5_55) BMask.empty))) s5_59)) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s5_3 (BMask.node BMask.empty s5_7))) (BMask.node (BMask.node s5_6 s5_8) (BMask.node s5_17 s5_28))) (BMask.node (BMask.node (BMask.node s5_11 s5_18) (BMask.node s5_16 s5_31)) (BMask.node (BMask.node s5_29 (BMask.node s5_12 s5_32)) (BMask.node s5_19 s5_6)))) (BMask.node s5_48 (BMask.node (BMask.node (BMask.node s5_29 (BMask.node s5_12 s5_57)) s5_42) (BMask.node (BMask.node s5_49 s5_17) BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s5_45 s5_16) (BMask.node s5_39 s5_31)) (BMask.node s5_37 s5_50)) s5_56) (BMask.node (BMask.node (BMask.node (BMask.node s5_45 s5_58) s5_42) s5_55) BMask.empty))) s5_59) BMask.empty)) BMask.empty)

def tr6N15_m6 : BMask :=
  let s6_0 := (BMask.node BMask.leaf BMask.leaf)
  let s6_1 := (BMask.node s6_0 BMask.empty)
  let s6_2 := (BMask.node s6_1 BMask.empty)
  let s6_3 := (BMask.node s6_1 s6_1)
  let s6_4 := (BMask.node BMask.empty (BMask.node BMask.empty (BMask.node BMask.empty (BMask.node s6_2 s6_3))))
  let s6_5 := (BMask.node BMask.empty (BMask.node BMask.empty s6_3))
  let s6_6 := (BMask.node BMask.empty s6_5)
  let s6_7 := (BMask.node BMask.empty s6_0)
  let s6_8 := (BMask.node s6_7 s6_1)
  let s6_9 := (BMask.node s6_8 BMask.empty)
  let s6_10 := (BMask.node s6_9 BMask.empty)
  let s6_11 := (BMask.node s6_0 s6_0)
  let s6_12 := (BMask.node s6_11 s6_1)
  let s6_13 := (BMask.node s6_12 BMask.empty)
  let s6_14 := (BMask.node s6_12 s6_2)
  let s6_15 := (BMask.node s6_13 s6_14)
  let s6_16 := (BMask.node s6_4 (BMask.node s6_6 (BMask.node s6_10 s6_15)))
  let s6_17 := (BMask.node BMask.empty s6_9)
  let s6_18 := (BMask.node s6_9 s6_14)
  let s6_19 := (BMask.node BMask.empty s6_18)
  let s6_20 := (BMask.node s6_8 s6_12)
  let s6_21 := (BMask.node s6_12 s6_12)
  let s6_22 := (BMask.node (BMask.node (BMask.node s6_20 s6_9) BMask.empty) (BMask.node (BMask.node s6_21 s6_9) (BMask.node s6_13 BMask.empty)))
  let s6_23 := (BMask.node s6_7 s6_11)
  let s6_24 := (BMask.node s6_7 BMask.empty)
  let s6_25 := (BMask.node s6_23 s6_24)
  let s6_26 := (BMask.node BMask.empty s6_25)
  let s6_27 := (BMask.node BMask.empty s6_7)
  let s6_28 := (BMask.node s6_27 s6_3)
  let s6_29 := (BMask.node BMask.empty s6_28)
  let s6_30 := (BMask.node s6_8 s6_3)
  let s6_31 := (BMask.node BMask.empty s6_8)
  let s6_32 := (BMask.node s6_31 s6_30)
  let s6_33 := (BMask.node BMask.leaf BMask.empty)
  let s6_34 := (BMask.node s6_0 s6_33)
  let s6_35 := (BMask.node s6_11 s6_34)
  let s6_36 := (BMask.node s6_35 s6_2)
  let s6_37 := (BMask.node s6_9 s6_36)
  let s6_38 := (BMask.node s6_27 s6_24)
  let s6_39 := (BMask.node BMask.empty s6_33)
  let s6_40 := (BMask.node BMask.empty s6_39)
  let s6_41 := (BMask.node s6_40 BMask.empty)
  let s6_42 := (BMask.node s6_38 s6_41)
  let s6_43 := (BMask.node s6_26 s6_42)
  let s6_44 := (BMask.node s6_7 s6_34)
  let s6_45 := (BMask.node s6_39 BMask.empty)
  let s6_46 := (BMask.node s6_44 s6_45)
  let s6_47 := (BMask.node (BMask.node s6_9 s6_46) s6_10)
  let s6_48 := (BMask.node s6_43 s6_47)
  let s6_49 := (BMask.node s6_11 BMask.empty)
  let s6_50 := (BMask.node s6_8 s6_49)
  let s6_51 := (BMask.node s6_50 s6_9)
  let s6_52 := (BMask.node s6_44 BMask.empty)
  let s6_53 := (BMask.node s6_31 s6_46)
  let s6_54 := (BMask.node s6_53 BMask.empty)
  let s6_55 := (BMask.node BMask.empty s6_6)
  let s6_56 := (BMask.node s6_23 s6_12)
  let s6_57 := (BMask.node s6_11 s6_11)
  let s6_58 := (BMask.node s6_57 s6_24)
  let s6_59 := (BMask.node (BMask.node BMask.empty s6_2) s6_58)
  let s6_60 := (BMask.node (BMask.node s6_23 s6_44) s6_36)
  let s6_61 := (BMask.node s6_23 s6_35)
  let s6_62 := (BMask.node s6_61 s6_46)
  let s6_63 := (BMask.node s6_8 s6_8)
  let s6_64 := (BMask.node s6_26 s6_62)
  let s6_65 := (BMask.node (BMask.node BMask.empty s6_24) s6_9)
  let s6_66 := (BMask.node s6_40 s6_45)
  let s6_67 := (BMask.node s6_66 BMask.empty)
  let s6_68 := (BMask.node s6_31 s6_9)
  let s6_69 := (BMask.node BMask.empty s6_41)
  let s6_70 := (BMask.node BMask.empty s6_46)
  let s6_71 := (BMask.node s6_70 BMask.empty)
  let s6_72 := (BMask.node s6_43 s6_71)
  let s6_73 := (BMask.node s6_59 s6_62)
  let s6_74 := (BMask.node (BMask.node BMask.empty s6_11) s6_35)
  let s6_75 := (BMask.node (BMask.node s6_74 s6_46) s6_67)
  let s6_76 := (BMask.node (BMask.node s6_73 s6_75) (BMask.node (BMask.node (BMask.node BMask.empty s6_66) s6_67) BMask.empty))
  let s6_77 := (BMask.node s6_70 s6_67)
  let s6_78 := (BMask.node s6_77 BMask.empty)
  let s6_79 := (BMask.node s6_2 BMask.empty)
  let s6_80 := (BMask.node s6_57 s6_3)
  let s6_81 := (BMask.node s6_27 s6_44)
  let s6_82 := (BMask.node s6_57 s6_35)
  let s6_83 := (BMask.node s6_34 BMask.empty)
  let s6_84 := (BMask.node s6_61 (BMask.node s6_35 s6_83))
  let s6_85 := (BMask.node BMask.empty s6_12)
  let s6_86 := (BMask.node s6_44 s6_83)
  let s6_87 := (BMask.node BMask.empty s6_69)
  let s6_88 := (BMask.node s6_86 BMask.empty)
  let s6_89 := (BMask.node (BMask.node s6_70 s6_88) BMask.empty)
  let s6_90 := (BMask.node (BMask.node (BMask.node s6_87 s6_77) s6_89) BMask.empty)
  let s6_91 := (BMask.node s6_17 s6_69)
  let s6_92 := (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s6_91 s6_71)) (BMask.node (BMask.node s6_64 (BMask.node (BMask.node s6_81 s6_46) s6_67)) s6_89)) (BMask.node (BMask.node (BMask.node s6_64 (BMask.node s6_84 s6_88)) (BMask.node (BMask.node (BMask.node s6_81 s6_86) s6_88) BMask.empty)) BMask.empty)) BMask.empty)
  let s6_93 := (BMask.node s6_6 s6_19)
  let s6_94 := (BMask.node s6_17 BMask.empty)
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s6_4) s6_16) (BMask.node s6_16 (BMask.node (BMask.node (BMask.node s6_17 s6_5) s6_19) s6_22))) (BMask.node (BMask.node (BMask.node s6_4 (BMask.node (BMask.node s6_26 s6_29) (BMask.node (BMask.node s6_9 s6_25) s6_15))) (BMask.node (BMask.node (BMask.node s6_17 s6_29) (BMask.node s6_26 s6_18)) s6_22)) (BMask.node (BMask.node (BMask.node (BMask.node s6_17 (BMask.node s6_20 s6_30)) (BMask.node s6_32 s6_37)) s6_48) (BMask.node (BMask.node (BMask.node s6_51 (BMask.node s6_20 s6_52)) s6_54) (BMask.node (BMask.node s6_51 BMask.empty) BMask.empty))))) (BMask.node (BMask.node (BMask.node (BMask.node s6_55 (BMask.node (BMask.node s6_26 (BMask.node s6_38 s6_28)) (BMask.node (BMask.node BMask.empty s6_56) s6_18))) (BMask.node (BMask.node (BMask.node s6_59 (BMask.node (BMask.node s6_23 s6_57) s6_56)) (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s6_1) s6_57) s6_56) s6_60)) (BMask.node (BMask.node (BMask.node s6_31 s6_25) s6_62) (BMask.node (BMask.node s6_63 s6_46) s6_10)))) (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s6_32) (BMask.node (BMask.node s6_31 s6_56) s6_60)) (BMask.node s6_64 s6_47)) (BMask.node (BMask.node (BMask.node s6_65 (BMask.node s6_31 s6_52)) (BMask.node s6_53 s6_67)) (BMask.node (BMask.node s6_65 BMask.empty) BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s6_17 (BMask.node s6_50 BMask.empty)) (BMask.node s6_68 s6_69)) s6_72) s6_76) (BMask.node (BMask.node (BMask.node (BMask.node s6_17 (BMask.node s6_50 s6_41)) s6_54) s6_78) BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s6_79 BMask.empty)) (BMask.node (BMask.node s6_13 s6_79) s6_5)) (BMask.node (BMask.node (BMask.node s6_63 (BMask.node s6_8 s6_2)) (BMask.node s6_14 s6_28)) (BMask.node (BMask.node BMask.empty (BMask.node s6_27 BMask.empty)) s6_18))) (BMask.node (BMask.node (BMask.node s6_68 (BMask.node (BMask.node s6_27 s6_8) s6_80)) (BMask.node (BMask.node s6_63 (BMask.node s6_57 s6_12)) s6_60)) (BMask.node (BMask.node s6_26 (BMask.node s6_81 s6_41)) s6_47))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s6_2 s6_2)) (BMask.node s6_21 s6_80)) (BMask.node (BMask.node (BMask.node s6_8 s6_23) s6_82) s6_84)) (BMask.node (BMask.node (BMask.node s6_85 s6_82) s6_84) (BMask.node (BMask.node s6_61 s6_86) (BMask.node s6_46 BMask.empty)))) (BMask.node (BMask.node s6_73 (BMask.node (BMask.node s6_74 s6_86) s6_67)) s6_78))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s6_79) (BMask.node s6_14 BMask.empty)) (BMask.node (BMask.node s6_63 s6_58) s6_42)) (BMask.node (BMask.node (BMask.node s6_85 (BMask.node s6_57 s6_49)) s6_62) s6_75)) s6_76) s6_90)) s6_92)) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s6_55 s6_93) (BMask.node s6_93 (BMask.node s6_94 (BMask.node (BMask.node s6_9 s6_9) s6_10)))) (BMask.node (BMask.node (BMask.node s6_6 (BMask.node s6_5 s6_37)) s6_48) (BMask.node (BMask.node s6_91 s6_77) (BMask.node s6_94 BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s6_87) s6_72) s6_76) s6_90)) s6_92) BMask.empty)) BMask.empty)

def tr6N15MaskedCover : List (List (List RowDir)) :=
[
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]]
]

theorem tr6N15_masked_check :
    checkMaskedTwoRowCover tr6N15_m0 [tr6N15_m6, tr6N15_m5, tr6N15_m4, tr6N15_m3, tr6N15_m2, tr6N15_m1]
      (tr6N14Cover.map fun cls => cls.flatMap extendWord) tr6N15MaskedCover = true := by
  decide +kernel

end SytHookConjectureRefutation.MaxLean
