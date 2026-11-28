/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowMasked
public import SytHookConjectureRefutation.MaxLeanTwoRowK6N15

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def tr6N16_m0 : BMask :=
  let s0_0 := (BMask.node BMask.leaf BMask.leaf)
  let s0_1 := (BMask.node s0_0 s0_0)
  let s0_2 := (BMask.node s0_1 s0_1)
  let s0_3 := (BMask.node s0_2 s0_2)
  let s0_4 := (BMask.node s0_1 (BMask.node s0_0 BMask.empty))
  let s0_5 := (BMask.node s0_2 s0_4)
  let s0_6 := (BMask.node s0_3 s0_5)
  let s0_7 := (BMask.node s0_5 (BMask.node s0_4 BMask.empty))
  let s0_8 := (BMask.node s0_6 s0_7)
  let s0_9 := (BMask.node s0_8 (BMask.node s0_7 BMask.empty))
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s0_3 s0_3) s0_6) s0_8) s0_9) (BMask.node s0_9 BMask.empty)) BMask.empty)

def tr6N16_m1 : BMask :=
  let s1_0 := (BMask.node BMask.leaf BMask.leaf)
  let s1_1 := (BMask.node s1_0 s1_0)
  let s1_2 := (BMask.node s1_1 s1_1)
  let s1_3 := (BMask.node s1_2 s1_2)
  let s1_4 := (BMask.node s1_0 (BMask.node BMask.leaf BMask.empty))
  let s1_5 := (BMask.node s1_1 s1_4)
  let s1_6 := (BMask.node s1_2 s1_5)
  let s1_7 := (BMask.node s1_3 s1_6)
  let s1_8 := (BMask.node s1_5 (BMask.node s1_4 BMask.empty))
  let s1_9 := (BMask.node s1_6 s1_8)
  let s1_10 := (BMask.node s1_7 s1_9)
  let s1_11 := (BMask.node s1_9 (BMask.node s1_8 BMask.empty))
  let s1_12 := (BMask.node s1_10 s1_11)
  let s1_13 := (BMask.node s1_12 (BMask.node s1_11 BMask.empty))
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s1_3 s1_3) s1_7) s1_10) s1_12) s1_13) (BMask.node s1_13 BMask.empty)) BMask.empty)

def tr6N16_m2 : BMask :=
  let s2_0 := (BMask.node BMask.leaf BMask.leaf)
  let s2_1 := (BMask.node s2_0 s2_0)
  let s2_2 := (BMask.node s2_1 s2_1)
  let s2_3 := (BMask.node s2_2 s2_2)
  let s2_4 := (BMask.node s2_3 s2_3)
  let s2_5 := (BMask.node s2_1 (BMask.node s2_0 BMask.empty))
  let s2_6 := (BMask.node s2_2 s2_5)
  let s2_7 := (BMask.node s2_3 s2_6)
  let s2_8 := (BMask.node s2_4 s2_7)
  let s2_9 := (BMask.node s2_6 (BMask.node s2_5 BMask.empty))
  let s2_10 := (BMask.node s2_7 s2_9)
  let s2_11 := (BMask.node s2_8 s2_10)
  let s2_12 := (BMask.node s2_10 (BMask.node s2_9 BMask.empty))
  let s2_13 := (BMask.node s2_11 s2_12)
  let s2_14 := (BMask.node s2_13 (BMask.node s2_12 BMask.empty))
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s2_4 s2_4) s2_8) s2_11) s2_13) s2_14) (BMask.node s2_14 BMask.empty)) BMask.empty)

def tr6N16_m3 : BMask :=
  let s3_0 := (BMask.node BMask.leaf BMask.leaf)
  let s3_1 := (BMask.node s3_0 s3_0)
  let s3_2 := (BMask.node s3_1 s3_1)
  let s3_3 := (BMask.node BMask.empty s3_0)
  let s3_4 := (BMask.node s3_2 s3_2)
  let s3_5 := (BMask.node s3_4 s3_4)
  let s3_6 := (BMask.node s3_0 (BMask.node BMask.leaf BMask.empty))
  let s3_7 := (BMask.node s3_1 s3_6)
  let s3_8 := (BMask.node s3_2 s3_7)
  let s3_9 := (BMask.node s3_4 s3_8)
  let s3_10 := (BMask.node s3_5 s3_9)
  let s3_11 := (BMask.node s3_7 (BMask.node s3_6 BMask.empty))
  let s3_12 := (BMask.node s3_8 s3_11)
  let s3_13 := (BMask.node s3_9 s3_12)
  let s3_14 := (BMask.node s3_10 s3_13)
  let s3_15 := (BMask.node s3_12 (BMask.node s3_11 BMask.empty))
  let s3_16 := (BMask.node s3_13 s3_15)
  let s3_17 := (BMask.node s3_14 s3_16)
  let s3_18 := (BMask.node s3_15 BMask.empty)
  let s3_19 := (BMask.node s3_16 s3_18)
  let s3_20 := (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s3_1) s3_2) s3_4) s3_9) s3_13) s3_16) s3_19) (BMask.node s3_19 BMask.empty))
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s3_0 BMask.empty)) (BMask.node s3_1 BMask.empty)) (BMask.node s3_2 (BMask.node s3_3 BMask.empty))) s3_5) s3_10) s3_14) s3_17) (BMask.node s3_17 (BMask.node (BMask.node (BMask.node s3_9 (BMask.node (BMask.node (BMask.node s3_3 s3_1) s3_7) s3_11)) s3_15) s3_18))) s3_20) (BMask.node s3_20 BMask.empty)) BMask.empty)

def tr6N16_m4 : BMask :=
  let s4_0 := (BMask.node BMask.leaf BMask.leaf)
  let s4_1 := (BMask.node s4_0 BMask.empty)
  let s4_2 := (BMask.node BMask.empty s4_1)
  let s4_3 := (BMask.node s4_2 BMask.empty)
  let s4_4 := (BMask.node BMask.empty s4_0)
  let s4_5 := (BMask.node s4_4 BMask.empty)
  let s4_6 := (BMask.node s4_0 s4_0)
  let s4_7 := (BMask.node s4_4 s4_6)
  let s4_8 := (BMask.node s4_7 s4_5)
  let s4_9 := (BMask.node s4_1 s4_4)
  let s4_10 := (BMask.node s4_1 s4_6)
  let s4_11 := (BMask.node s4_9 s4_10)
  let s4_12 := (BMask.node BMask.empty s4_4)
  let s4_13 := (BMask.node s4_6 s4_1)
  let s4_14 := (BMask.node s4_13 BMask.empty)
  let s4_15 := (BMask.node s4_6 s4_6)
  let s4_16 := (BMask.node s4_10 s4_15)
  let s4_17 := (BMask.node s4_13 s4_13)
  let s4_18 := (BMask.node s4_2 (BMask.node s4_6 BMask.empty))
  let s4_19 := (BMask.node s4_15 s4_15)
  let s4_20 := (BMask.node s4_15 s4_13)
  let s4_21 := (BMask.node s4_19 s4_20)
  let s4_22 := (BMask.node s4_20 s4_14)
  let s4_23 := (BMask.node s4_7 s4_13)
  let s4_24 := (BMask.node s4_7 s4_15)
  let s4_25 := (BMask.node s4_24 s4_19)
  let s4_26 := (BMask.node s4_25 s4_21)
  let s4_27 := (BMask.node s4_20 s4_20)
  let s4_28 := (BMask.node s4_24 s4_20)
  let s4_29 := (BMask.node BMask.empty s4_6)
  let s4_30 := (BMask.node s4_29 s4_15)
  let s4_31 := (BMask.node s4_4 s4_1)
  let s4_32 := (BMask.node s4_31 BMask.empty)
  let s4_33 := (BMask.node s4_23 s4_32)
  let s4_34 := (BMask.node s4_27 s4_33)
  let s4_35 := (BMask.node (BMask.node s4_20 s4_32) BMask.empty)
  let s4_36 := (BMask.node s4_30 s4_19)
  let s4_37 := (BMask.node s4_36 s4_21)
  let s4_38 := (BMask.node s4_21 s4_22)
  let s4_39 := (BMask.node s4_37 s4_38)
  let s4_40 := (BMask.node s4_23 s4_14)
  let s4_41 := (BMask.node s4_7 (BMask.node s4_4 (BMask.node (BMask.node BMask.leaf BMask.empty) BMask.empty)))
  let s4_42 := (BMask.node s4_29 s4_13)
  let s4_43 := (BMask.node s4_30 s4_20)
  let s4_44 := (BMask.node s4_10 s4_10)
  let s4_45 := (BMask.node s4_22 BMask.empty)
  let s4_46 := (BMask.node (BMask.node s4_43 s4_22) s4_45)
  let s4_47 := (BMask.node (BMask.node s4_37 (BMask.node s4_28 s4_40)) s4_46)
  let s4_48 := (BMask.node s4_38 s4_45)
  let s4_49 := (BMask.node (BMask.node (BMask.node (BMask.node s4_37 (BMask.node s4_28 s4_33)) s4_48) (BMask.node s4_48 BMask.empty)) BMask.empty)
  let s4_50 := (BMask.node s4_15 s4_31)
  let s4_51 := (BMask.node (BMask.node s4_29 s4_31) s4_20)
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s4_3 BMask.empty)) (BMask.node (BMask.node (BMask.node BMask.empty s4_5) s4_8) (BMask.node (BMask.node (BMask.node s4_1 BMask.empty) s4_5) s4_11))) (BMask.node (BMask.node (BMask.node s4_3 (BMask.node s4_12 s4_5)) (BMask.node (BMask.node s4_9 s4_5) s4_11)) (BMask.node (BMask.node s4_14 s4_16) (BMask.node s4_14 s4_17)))) (BMask.node (BMask.node (BMask.node (BMask.node s4_18 s4_8) (BMask.node s4_16 s4_19)) (BMask.node (BMask.node s4_19 s4_19) s4_21)) (BMask.node (BMask.node (BMask.node s4_20 s4_19) s4_21) (BMask.node (BMask.node s4_20 s4_8) s4_22)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s4_18 s4_14) (BMask.node s4_23 (BMask.node s4_15 s4_10))) s4_26) (BMask.node s4_26 (BMask.node (BMask.node s4_19 s4_23) s4_22))) (BMask.node (BMask.node (BMask.node s4_27 s4_28) (BMask.node (BMask.node s4_30 s4_23) s4_22)) (BMask.node s4_34 s4_35)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s4_2 s4_5) (BMask.node s4_15 s4_5)) s4_25) s4_37) s4_39) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s4_2 s4_13) s4_19) s4_28) (BMask.node s4_28 s4_22)) (BMask.node (BMask.node s4_27 s4_40) s4_35))) (BMask.node (BMask.node (BMask.node (BMask.node s4_27 (BMask.node s4_24 s4_8)) (BMask.node (BMask.node (BMask.node s4_12 s4_7) s4_41) (BMask.node s4_42 (BMask.node (BMask.node s4_1 s4_1) BMask.empty)))) (BMask.node (BMask.node s4_43 s4_40) (BMask.node (BMask.node (BMask.node s4_10 s4_13) s4_14) BMask.empty))) (BMask.node (BMask.node s4_34 (BMask.node (BMask.node s4_42 s4_32) BMask.empty)) BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s4_3) (BMask.node s4_42 s4_44)) s4_37) (BMask.node (BMask.node (BMask.node (BMask.node s4_2 s4_15) s4_19) s4_21) s4_38)) (BMask.node s4_39 s4_46)) (BMask.node s4_47 (BMask.node (BMask.node (BMask.node (BMask.node s4_23 s4_20) s4_40) s4_45) BMask.empty))) s4_49)) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s4_3 s4_44)) (BMask.node s4_36 (BMask.node s4_20 s4_17))) (BMask.node (BMask.node (BMask.node (BMask.node s4_2 s4_7) s4_19) s4_27) (BMask.node (BMask.node s4_50 s4_8) (BMask.node s4_14 s4_14)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s4_2 s4_31) s4_20) s4_28) (BMask.node (BMask.node s4_30 s4_41) s4_22)) (BMask.node (BMask.node s4_51 s4_33) (BMask.node (BMask.node s4_50 s4_32) BMask.empty)))) (BMask.node s4_47 (BMask.node (BMask.node (BMask.node s4_51 s4_40) s4_45) BMask.empty))) s4_49) BMask.empty)) BMask.empty)

def tr6N16_m5 : BMask :=
  let s5_0 := (BMask.node BMask.leaf BMask.leaf)
  let s5_1 := (BMask.node s5_0 BMask.empty)
  let s5_2 := (BMask.node s5_1 BMask.empty)
  let s5_3 := (BMask.node s5_1 s5_1)
  let s5_4 := (BMask.node s5_2 s5_3)
  let s5_5 := (BMask.node BMask.empty (BMask.node BMask.empty (BMask.node (BMask.node s5_2 BMask.empty) s5_4)))
  let s5_6 := (BMask.node BMask.empty s5_1)
  let s5_7 := (BMask.node s5_6 BMask.empty)
  let s5_8 := (BMask.node s5_7 BMask.empty)
  let s5_9 := (BMask.node BMask.empty s5_4)
  let s5_10 := (BMask.node s5_0 s5_0)
  let s5_11 := (BMask.node s5_10 s5_1)
  let s5_12 := (BMask.node s5_11 BMask.empty)
  let s5_13 := (BMask.node s5_12 BMask.empty)
  let s5_14 := (BMask.node s5_11 s5_2)
  let s5_15 := (BMask.node s5_12 s5_14)
  let s5_16 := (BMask.node BMask.empty s5_10)
  let s5_17 := (BMask.node BMask.empty s5_0)
  let s5_18 := (BMask.node s5_17 BMask.empty)
  let s5_19 := (BMask.node s5_16 s5_18)
  let s5_20 := (BMask.node BMask.empty s5_19)
  let s5_21 := (BMask.node (BMask.node s5_1 s5_17) s5_3)
  let s5_22 := (BMask.node BMask.empty s5_17)
  let s5_23 := (BMask.node s5_22 s5_18)
  let s5_24 := (BMask.node BMask.empty s5_21)
  let s5_25 := (BMask.node s5_6 (BMask.node s5_10 BMask.empty))
  let s5_26 := (BMask.node s5_17 s5_1)
  let s5_27 := (BMask.node s5_26 BMask.empty)
  let s5_28 := (BMask.node (BMask.node s5_1 s5_10) s5_3)
  let s5_29 := (BMask.node s5_6 s5_26)
  let s5_30 := (BMask.node s5_17 s5_10)
  let s5_31 := (BMask.node s5_30 s5_18)
  let s5_32 := (BMask.node s5_10 s5_10)
  let s5_33 := (BMask.node s5_32 s5_11)
  let s5_34 := (BMask.node s5_33 s5_27)
  let s5_35 := (BMask.node s5_34 BMask.empty)
  let s5_36 := (BMask.node s5_34 s5_13)
  let s5_37 := (BMask.node BMask.empty s5_8)
  let s5_38 := (BMask.node BMask.empty s5_18)
  let s5_39 := (BMask.node s5_38 s5_27)
  let s5_40 := (BMask.node BMask.empty (BMask.node s5_23 s5_21))
  let s5_41 := (BMask.node s5_7 s5_28)
  let s5_42 := (BMask.node s5_6 s5_32)
  let s5_43 := (BMask.node s5_30 s5_11)
  let s5_44 := (BMask.node s5_22 s5_26)
  let s5_45 := (BMask.node s5_44 s5_27)
  let s5_46 := (BMask.node s5_43 s5_27)
  let s5_47 := (BMask.node (BMask.node s5_25 s5_12) s5_46)
  let s5_48 := (BMask.node s5_38 s5_31)
  let s5_49 := (BMask.node s5_38 (BMask.node s5_2 s5_2))
  let s5_50 := (BMask.node s5_7 s5_7)
  let s5_51 := (BMask.node (BMask.node s5_3 BMask.empty) BMask.empty)
  let s5_52 := (BMask.node BMask.empty s5_23)
  let s5_53 := (BMask.node s5_7 s5_19)
  let s5_54 := (BMask.node s5_53 s5_15)
  let s5_55 := (BMask.node s5_16 s5_32)
  let s5_56 := (BMask.node BMask.leaf BMask.empty)
  let s5_57 := (BMask.node s5_0 s5_56)
  let s5_58 := (BMask.node s5_10 s5_57)
  let s5_59 := (BMask.node s5_32 s5_58)
  let s5_60 := (BMask.node s5_55 s5_59)
  let s5_61 := (BMask.node BMask.empty s5_56)
  let s5_62 := (BMask.node s5_30 (BMask.node s5_17 s5_61))
  let s5_63 := (BMask.node s5_57 BMask.empty)
  let s5_64 := (BMask.node s5_58 s5_63)
  let s5_65 := (BMask.node s5_59 s5_64)
  let s5_66 := (BMask.node s5_6 s5_11)
  let s5_67 := (BMask.node s5_30 s5_58)
  let s5_68 := (BMask.node s5_17 s5_57)
  let s5_69 := (BMask.node s5_61 BMask.empty)
  let s5_70 := (BMask.node s5_68 s5_69)
  let s5_71 := (BMask.node BMask.empty s5_7)
  let s5_72 := (BMask.node s5_16 BMask.empty)
  let s5_73 := (BMask.node BMask.empty s5_26)
  let s5_74 := (BMask.node s5_16 s5_58)
  let s5_75 := (BMask.node s5_1 s5_57)
  let s5_76 := (BMask.node s5_68 BMask.empty)
  let s5_77 := (BMask.node s5_43 s5_76)
  let s5_78 := (BMask.node BMask.empty s5_57)
  let s5_79 := (BMask.node s5_78 BMask.empty)
  let s5_80 := (BMask.node (BMask.node s5_6 s5_63) BMask.empty)
  let s5_81 := (BMask.node BMask.empty s5_61)
  let s5_82 := (BMask.node BMask.empty (BMask.node s5_81 BMask.empty))
  let s5_83 := (BMask.node s5_74 s5_70)
  let s5_84 := (BMask.node s5_20 s5_83)
  let s5_85 := (BMask.node s5_22 s5_68)
  let s5_86 := (BMask.node s5_78 s5_69)
  let s5_87 := (BMask.node BMask.empty s5_86)
  let s5_88 := (BMask.node s5_16 s5_11)
  let s5_89 := (BMask.node s5_55 s5_62)
  let s5_90 := (BMask.node s5_68 s5_63)
  let s5_91 := (BMask.node s5_74 s5_90)
  let s5_92 := (BMask.node s5_90 BMask.empty)
  let s5_93 := (BMask.node s5_7 s5_86)
  let s5_94 := (BMask.node BMask.empty (BMask.node s5_7 s5_72))
  let s5_95 := (BMask.node BMask.empty s5_30)
  let s5_96 := (BMask.node (BMask.node s5_81 s5_63) BMask.empty)
  let s5_97 := (BMask.node (BMask.node s5_84 (BMask.node s5_83 s5_96)) (BMask.node (BMask.node s5_87 s5_92) BMask.empty))
  let s5_98 := (BMask.node s5_44 s5_70)
  let s5_99 := (BMask.node s5_98 s5_80)
  let s5_100 := (BMask.node (BMask.node (BMask.node (BMask.node s5_16 s5_26) s5_64) s5_92) BMask.empty)
  let s5_101 := (BMask.node s5_94 (BMask.node (BMask.node s5_55 s5_31) (BMask.node s5_88 s5_7)))
  let s5_102 := (BMask.node (BMask.node s5_95 s5_43) s5_77)
  let s5_103 := (BMask.node (BMask.node (BMask.node (BMask.node s5_101 (BMask.node s5_102 (BMask.node (BMask.node s5_44 s5_76) BMask.empty))) (BMask.node (BMask.node (BMask.node (BMask.node s5_29 s5_33) s5_77) (BMask.node (BMask.node s5_88 s5_70) (BMask.node (BMask.node s5_78 s5_63) BMask.empty))) s5_100)) (BMask.node (BMask.node (BMask.node (BMask.node s5_60 s5_65) (BMask.node (BMask.node s5_67 s5_64) s5_92)) (BMask.node (BMask.node (BMask.node s5_74 s5_64) s5_92) BMask.empty)) BMask.empty)) BMask.empty)
  let s5_104 := (BMask.node BMask.empty s5_9)
  let s5_105 := (BMask.node s5_104 (BMask.node s5_8 s5_15))
  let s5_106 := (BMask.node s5_8 BMask.empty)
  let s5_107 := (BMask.node BMask.empty s5_50)
  let s5_108 := (BMask.node s5_98 BMask.empty)
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s5_5) (BMask.node s5_5 (BMask.node (BMask.node s5_8 s5_9) (BMask.node s5_13 s5_15)))) (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s5_20 (BMask.node (BMask.node s5_2 s5_18) s5_21))) (BMask.node (BMask.node (BMask.node s5_7 s5_23) s5_24) (BMask.node (BMask.node s5_12 s5_19) s5_15))) (BMask.node (BMask.node (BMask.node (BMask.node s5_25 s5_27) (BMask.node BMask.empty s5_28)) (BMask.node (BMask.node s5_29 s5_31) s5_15)) (BMask.node s5_35 s5_36)))) (BMask.node (BMask.node (BMask.node (BMask.node s5_37 (BMask.node s5_39 s5_9)) (BMask.node s5_40 (BMask.node (BMask.node s5_27 s5_19) s5_15))) (BMask.node (BMask.node (BMask.node s5_39 s5_41) (BMask.node (BMask.node s5_42 s5_31) (BMask.node (BMask.node s5_32 s5_26) s5_14))) (BMask.node (BMask.node (BMask.node s5_43 s5_31) s5_45) s5_36))) (BMask.node (BMask.node (BMask.node s5_47 (BMask.node s5_48 s5_49)) (BMask.node (BMask.node s5_20 s5_45) (BMask.node s5_50 s5_51))) (BMask.node (BMask.node (BMask.node (BMask.node s5_33 s5_12) s5_46) (BMask.node s5_39 BMask.empty)) (BMask.node s5_35 BMask.empty))))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s5_37 (BMask.node s5_48 (BMask.node s5_38 s5_21))) (BMask.node (BMask.node s5_52 s5_24) s5_54)) (BMask.node (BMask.node (BMask.node s5_20 s5_60) (BMask.node (BMask.node (BMask.node s5_16 s5_30) s5_62) s5_65)) (BMask.node (BMask.node (BMask.node s5_66 s5_67) (BMask.node s5_67 s5_70)) (BMask.node (BMask.node (BMask.node s5_11 s5_11) s5_70) s5_13)))) (BMask.node (BMask.node (BMask.node (BMask.node s5_71 (BMask.node s5_66 s5_72)) (BMask.node (BMask.node s5_73 s5_62) (BMask.node s5_74 (BMask.node s5_75 s5_2)))) (BMask.node (BMask.node (BMask.node s5_73 s5_43) s5_77) (BMask.node (BMask.node s5_29 s5_70) s5_51))) (BMask.node (BMask.node (BMask.node (BMask.node s5_66 s5_27) (BMask.node s5_66 s5_79)) (BMask.node (BMask.node s5_73 s5_70) s5_80)) (BMask.node (BMask.node (BMask.node (BMask.node s5_26 s5_11) s5_27) BMask.empty) BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s5_6 s5_18) s5_12) s5_46) (BMask.node s5_48 (BMask.node s5_38 BMask.empty))) (BMask.node (BMask.node s5_52 s5_82) (BMask.node (BMask.node BMask.empty s5_79) BMask.empty))) (BMask.node (BMask.node s5_84 (BMask.node (BMask.node s5_85 s5_70) s5_80)) (BMask.node (BMask.node s5_87 s5_80) BMask.empty))) (BMask.node (BMask.node (BMask.node s5_47 (BMask.node (BMask.node s5_38 s5_70) (BMask.node (BMask.node BMask.empty s5_69) BMask.empty))) (BMask.node (BMask.node s5_87 BMask.empty) BMask.empty)) BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s5_71 s5_9)) (BMask.node s5_40 s5_54)) (BMask.node (BMask.node (BMask.node BMask.empty s5_41) (BMask.node (BMask.node s5_42 s5_62) s5_65)) (BMask.node (BMask.node s5_53 s5_83) (BMask.node (BMask.node s5_12 s5_86) s5_13)))) (BMask.node (BMask.node (BMask.node (BMask.node s5_71 (BMask.node s5_88 s5_72)) (BMask.node s5_89 (BMask.node s5_74 (BMask.node s5_75 s5_63)))) (BMask.node (BMask.node (BMask.node s5_42 s5_59) (BMask.node s5_59 s5_90)) (BMask.node s5_91 (BMask.node s5_64 BMask.empty)))) (BMask.node (BMask.node s5_84 (BMask.node s5_91 s5_92)) (BMask.node (BMask.node s5_93 s5_92) BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node s5_94 (BMask.node s5_89 (BMask.node s5_74 s5_79))) (BMask.node (BMask.node (BMask.node s5_95 s5_67) (BMask.node s5_67 s5_90)) (BMask.node (BMask.node s5_85 s5_90) s5_96))) s5_97) (BMask.node (BMask.node (BMask.node (BMask.node s5_71 s5_50) s5_99) s5_100) BMask.empty))) s5_103)) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s5_104) s5_105) (BMask.node s5_105 (BMask.node s5_106 (BMask.node s5_13 s5_13)))) (BMask.node (BMask.node (BMask.node s5_107 (BMask.node (BMask.node s5_73 s5_31) s5_49)) (BMask.node (BMask.node s5_20 s5_82) (BMask.node s5_93 s5_51))) (BMask.node (BMask.node s5_107 s5_108) (BMask.node s5_106 BMask.empty)))) (BMask.node (BMask.node (BMask.node s5_101 (BMask.node s5_102 s5_108)) s5_97) (BMask.node (BMask.node (BMask.node s5_107 s5_99) s5_100) BMask.empty))) s5_103) BMask.empty)) BMask.empty)

def tr6N16_m6 : BMask :=
  let s6_0 := (BMask.node BMask.leaf BMask.leaf)
  let s6_1 := (BMask.node s6_0 BMask.empty)
  let s6_2 := (BMask.node s6_1 BMask.empty)
  let s6_3 := (BMask.node s6_2 BMask.empty)
  let s6_4 := (BMask.node s6_2 s6_2)
  let s6_5 := (BMask.node BMask.empty (BMask.node BMask.empty (BMask.node BMask.empty (BMask.node s6_3 s6_4))))
  let s6_6 := (BMask.node BMask.empty (BMask.node BMask.empty (BMask.node BMask.empty s6_4)))
  let s6_7 := (BMask.node BMask.empty s6_1)
  let s6_8 := (BMask.node s6_7 BMask.empty)
  let s6_9 := (BMask.node s6_8 BMask.empty)
  let s6_10 := (BMask.node s6_9 BMask.empty)
  let s6_11 := (BMask.node s6_0 s6_0)
  let s6_12 := (BMask.node s6_11 s6_1)
  let s6_13 := (BMask.node s6_12 BMask.empty)
  let s6_14 := (BMask.node s6_13 BMask.empty)
  let s6_15 := (BMask.node s6_13 s6_3)
  let s6_16 := (BMask.node s6_5 (BMask.node s6_6 (BMask.node s6_10 (BMask.node s6_14 s6_15))))
  let s6_17 := (BMask.node (BMask.node (BMask.node s6_1 s6_1) BMask.empty) s6_3)
  let s6_18 := (BMask.node s6_6 (BMask.node BMask.empty (BMask.node s6_9 s6_17)))
  let s6_19 := (BMask.node s6_11 BMask.empty)
  let s6_20 := (BMask.node BMask.empty s6_0)
  let s6_21 := (BMask.node s6_20 s6_1)
  let s6_22 := (BMask.node s6_21 BMask.empty)
  let s6_23 := (BMask.node (BMask.node s6_7 s6_19) s6_22)
  let s6_24 := (BMask.node (BMask.node s6_23 BMask.empty) BMask.empty)
  let s6_25 := (BMask.node BMask.empty s6_6)
  let s6_26 := (BMask.node s6_22 BMask.empty)
  let s6_27 := (BMask.node s6_20 BMask.empty)
  let s6_28 := (BMask.node BMask.empty s6_27)
  let s6_29 := (BMask.node (BMask.node s6_28 s6_22) BMask.empty)
  let s6_30 := (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s6_9) s6_29) BMask.empty) BMask.empty)
  let s6_31 := (BMask.node s6_25 s6_18)
  let s6_32 := (BMask.node BMask.empty s6_11)
  let s6_33 := (BMask.node s6_32 s6_27)
  let s6_34 := (BMask.node BMask.empty s6_33)
  let s6_35 := (BMask.node BMask.empty s6_20)
  let s6_36 := (BMask.node s6_35 s6_27)
  let s6_37 := (BMask.node BMask.empty s6_36)
  let s6_38 := (BMask.node s6_35 BMask.empty)
  let s6_39 := (BMask.node BMask.empty s6_38)
  let s6_40 := (BMask.node (BMask.node s6_8 s6_33) s6_17)
  let s6_41 := (BMask.node BMask.empty s6_8)
  let s6_42 := (BMask.node s6_32 BMask.empty)
  let s6_43 := (BMask.node BMask.empty s6_42)
  let s6_44 := (BMask.node BMask.empty s6_21)
  let s6_45 := (BMask.node s6_20 s6_11)
  let s6_46 := (BMask.node s6_45 s6_27)
  let s6_47 := (BMask.node s6_8 s6_8)
  let s6_48 := (BMask.node s6_41 BMask.empty)
  let s6_49 := (BMask.node BMask.empty s6_48)
  let s6_50 := (BMask.node BMask.empty s6_39)
  let s6_51 := (BMask.node (BMask.node s6_44 s6_22) BMask.empty)
  let s6_52 := (BMask.node s6_48 s6_48)
  let s6_53 := (BMask.node BMask.empty (BMask.node s6_34 (BMask.node s6_28 BMask.empty)))
  let s6_54 := (BMask.node s6_37 BMask.empty)
  let s6_55 := (BMask.node s6_49 BMask.empty)
  let s6_56 := (BMask.node s6_34 BMask.empty)
  let s6_57 := (BMask.node s6_10 s6_10)
  let s6_58 := (BMask.node BMask.empty (BMask.node s6_8 s6_42))
  let s6_59 := (BMask.node s6_11 s6_11)
  let s6_60 := (BMask.node s6_35 s6_21)
  let s6_61 := (BMask.node s6_60 BMask.empty)
  let s6_62 := (BMask.node s6_60 s6_22)
  let s6_63 := (BMask.node (BMask.node s6_53 (BMask.node s6_54 BMask.empty)) s6_55)
  let s6_64 := (BMask.node BMask.empty s6_47)
  let s6_65 := (BMask.node s6_62 BMask.empty)
  let s6_66 := (BMask.node (BMask.node s6_64 s6_65) BMask.empty)
  let s6_67 := (BMask.node (BMask.node (BMask.node BMask.empty s6_49) s6_66) BMask.empty)
  let s6_68 := (BMask.node s6_32 s6_12)
  let s6_69 := (BMask.node s6_45 s6_12)
  let s6_70 := (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node (BMask.node (BMask.node s6_64 s6_51) s6_52) s6_66)) (BMask.node (BMask.node (BMask.node (BMask.node s6_58 (BMask.node (BMask.node (BMask.node s6_32 s6_59) s6_46) (BMask.node s6_68 s6_8))) (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s6_45) s6_69) (BMask.node s6_69 s6_22)) s6_65)) (BMask.node (BMask.node (BMask.node s6_34 (BMask.node s6_68 s6_22)) s6_65) BMask.empty)) BMask.empty)) BMask.empty)
  (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty s6_5) s6_16) (BMask.node s6_16 (BMask.node s6_18 (BMask.node s6_24 (BMask.node (BMask.node (BMask.node (BMask.node s6_12 s6_19) s6_22) BMask.empty) (BMask.node s6_14 BMask.empty)))))) (BMask.node (BMask.node (BMask.node s6_25 (BMask.node s6_6 (BMask.node BMask.empty (BMask.node s6_26 s6_15)))) (BMask.node s6_18 (BMask.node (BMask.node s6_29 BMask.empty) (BMask.node (BMask.node (BMask.node (BMask.node s6_21 s6_27) s6_22) BMask.empty) (BMask.node s6_26 BMask.empty))))) (BMask.node s6_30 (BMask.node (BMask.node (BMask.node (BMask.node s6_23 s6_9) s6_29) BMask.empty) (BMask.node s6_24 BMask.empty))))) (BMask.node (BMask.node (BMask.node s6_31 (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s6_34 (BMask.node s6_28 (BMask.node (BMask.node s6_1 s6_20) s6_2)))) (BMask.node (BMask.node s6_37 s6_39) s6_40)) (BMask.node (BMask.node (BMask.node s6_41 s6_43) (BMask.node (BMask.node s6_44 s6_46) BMask.empty)) (BMask.node (BMask.node s6_47 BMask.empty) s6_10)))) (BMask.node (BMask.node (BMask.node s6_49 (BMask.node s6_50 (BMask.node s6_43 BMask.empty))) (BMask.node (BMask.node (BMask.node BMask.empty s6_41) s6_51) BMask.empty)) (BMask.node (BMask.node s6_52 s6_49) (BMask.node (BMask.node s6_48 BMask.empty) BMask.empty)))) (BMask.node (BMask.node s6_30 (BMask.node (BMask.node s6_53 (BMask.node s6_54 s6_48)) s6_55)) (BMask.node s6_30 BMask.empty)))) (BMask.node (BMask.node (BMask.node (BMask.node s6_31 (BMask.node (BMask.node s6_6 (BMask.node s6_50 s6_40)) (BMask.node (BMask.node BMask.empty s6_56) s6_57))) (BMask.node (BMask.node (BMask.node s6_49 (BMask.node (BMask.node BMask.empty (BMask.node s6_36 s6_38)) s6_56)) (BMask.node (BMask.node s6_58 (BMask.node (BMask.node (BMask.node s6_7 s6_59) s6_46) s6_61)) (BMask.node (BMask.node s6_37 s6_62) s6_48))) (BMask.node (BMask.node s6_53 (BMask.node (BMask.node s6_34 s6_62) s6_48)) s6_55))) (BMask.node (BMask.node (BMask.node (BMask.node BMask.empty (BMask.node s6_50 (BMask.node s6_39 BMask.empty))) (BMask.node (BMask.node s6_50 (BMask.node s6_34 s6_61)) (BMask.node (BMask.node s6_37 s6_61) BMask.empty))) s6_63) s6_67)) s6_70)) (BMask.node (BMask.node (BMask.node (BMask.node (BMask.node s6_31 (BMask.node s6_18 (BMask.node BMask.empty s6_57))) BMask.empty) (BMask.node (BMask.node BMask.empty s6_63) s6_67)) s6_70) BMask.empty)) BMask.empty)

def tr6N16MaskedCover : List (List (List RowDir)) :=
[
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B], [RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B]],
  [[RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T], [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]]
]

theorem tr6N16_masked_check :
    checkMaskedTwoRowCover tr6N16_m0 [tr6N16_m6, tr6N16_m5, tr6N16_m4, tr6N16_m3, tr6N16_m2, tr6N16_m1]
      (tr6N15MaskedCover.map fun cls => cls.flatMap extendWord) tr6N16MaskedCover = true := by
  decide +kernel

end SytHookConjectureRefutation.MaxLean
