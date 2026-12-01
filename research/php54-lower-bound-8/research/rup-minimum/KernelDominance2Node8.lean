import KernelDominance2Node7

namespace RUPResearch.KernelDominance2

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2147483648 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false)}

def a2147483680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false)}

def a2147484160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false)}

def a2147485696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false)}

def a2147491840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false)}

def a2147516416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false)}

def a2147614720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false)}

def a2148007936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false)}

def a2149580800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false)}

def a2155872256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false)}

def a2684354560 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false)}

def a36507222016 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false)}

def a139586437120 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,2),false)}

theorem r128 : RobS (insert first (PHP 5 4)) 4 (↑a2147483648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2147483648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483648 a2147483650 (by decide +kernel) r117)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483648 a2147483650 ((0,0),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a2147483648 a2147483656 ((0,1),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a2147483648 a2147483680 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2147483656 a2147483680 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483648 a2147483776 ((0,3),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a2147483648 a2147484160 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483650 a2147484160 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2147483648 a2147485696 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483656 a2147485696 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483648 a2147491840 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a2147483656 a2147491840 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483648 a2147516416 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483776 a2147516416 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a2147483648 a2147614720 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2147483650 a2147614720 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2147483648 a2148007936 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2147483656 a2148007936 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483648 a2149580800 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a2147483656 a2149580800 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483648 a2155872256 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2147483776 a2155872256 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a2147483648 a2181038080 ((3,0),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a2147483648 a2281701376 ((3,1),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a2147483648 a2684354560 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2281701376 a2684354560 (by decide +kernel) (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a2147483648 a2147483648 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483648 a10737418240 ((4,0),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a2147483648 a36507222016 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a36507222016) (by decide +kernel) (transport p5_43012 p4_1302 a2050 a36507222016 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2147483648 a139586437120 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 3 (↑a139586437120) (by decide +kernel) (transport p5_43012 p4_2301 a2050 a139586437120 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2147483648 a551903297536 ((4,3),false) (by decide +kernel) (by decide +kernel) r89)

def a134217728 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false)}

def a134217760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false)}

def a134218240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false)}

def a134219776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false)}

def a134225920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false)}

def a134250496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false)}

def a134348800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false)}

def a134742016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false)}

def a136314880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false)}

def a142606336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false)}

def a34493956096 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false)}

def a137573171200 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,2),false)}

theorem r129 : RobS (insert first (PHP 5 4)) 4 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217728 a134217730 (by decide +kernel) r118)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217728 a134217730 ((0,0),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a134217728 a134217736 ((0,1),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a134217728 a134217760 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a536870920 a134217760 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a134217728 a134217856 ((0,3),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a134217728 a134218240 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217730 a134218240 (by decide +kernel) (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a134217728 a134219776 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217736 a134219776 (by decide +kernel) (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a134217728 a134225920 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a536870920 a134225920 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a134217728 a134250496 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217856 a134250496 (by decide +kernel) (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217728 a134348800 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a134217730 a134348800 (by decide +kernel) (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a134217728 a134742016 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a134217736 a134742016 (by decide +kernel) (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a134217728 a136314880 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a536870920 a136314880 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a134217728 a142606336 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a134217856 a142606336 (by decide +kernel) (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217728 a167772160 ((3,0),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a134217728 a134217728 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217728 a671088640 ((3,2),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a134217728 a2281701376 ((3,3),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a134217728 a8724152320 ((4,0),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a134217728 a34493956096 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34493956096) (by decide +kernel) (transport p5_34012 p4_1023 a514 a34493956096 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a134217728 a137573171200 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 3 (↑a137573171200) (by decide +kernel) (transport p5_34012 p4_1203 a2050 a137573171200 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a134217728 a549890031616 ((4,3),false) (by decide +kernel) (by decide +kernel) r91)

def a33554432 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false)}

def a33554464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false)}

def a33554944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false)}

def a33556480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false)}

def a33562624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false)}

def a33587200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false)}

def a33685504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false)}

def a34078720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false)}

def a35651584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false)}

def a41943040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false)}

def a570425344 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false)}

def a34393292800 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false)}

def a137472507904 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,2),false)}

theorem r130 : RobS (insert first (PHP 5 4)) 4 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554432 a33554434 (by decide +kernel) r111)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554432 a33554434 ((0,0),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a33554432 a33554440 ((0,1),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a33554432 a33554464 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a33554440 a33554464 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a33554432 a33554560 ((0,3),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a33554432 a33554944 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554434 a33554944 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a33554432 a33556480 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554440 a33556480 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a33554432 a33562624 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a33554440 a33562624 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a33554432 a33587200 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554560 a33587200 (by decide +kernel) (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a33554432 a33685504 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a33554434 a33685504 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a33554432 a34078720 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a33554440 a34078720 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a33554432 a35651584 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a33554440 a35651584 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a33554432 a41943040 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a33554560 a41943040 (by decide +kernel) (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a33554432 a33554432 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554432 a167772160 ((3,1),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a33554432 a570425344 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a167772160 a570425344 (by decide +kernel) (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a33554432 a2181038080 ((3,3),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a33554432 a8623489024 ((4,0),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a33554432 a34393292800 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34393292800) (by decide +kernel) (transport p5_34012 p4_0123 a2050 a34393292800 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a33554432 a137472507904 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 3 (↑a137472507904) (by decide +kernel) (transport p5_34012 p4_0213 a2050 a137472507904 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a33554432 a549789368320 ((4,3),false) (by decide +kernel) (by decide +kernel) r93)

def a128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false)}

def a160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false)}

def a640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false)}

def a2176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false)}

def a8320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false)}

def a131200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false)}

def a524416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false)}

def a2097280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false)}

def a8388736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false)}

def a536871040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false)}

def a34359738496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false)}

def a137438953600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,2),false)}

theorem r131 : RobS (insert first (PHP 5 4)) 4 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a128 a130 (by decide +kernel) r106)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a128 a130 ((0,0),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a128 a136 ((0,1),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a128 a160 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a136 a160 (by decide +kernel) (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a128 a128 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a128 a640 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32770 a640 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a128 a2176 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32776 a2176 (by decide +kernel) (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a128 a8320 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a32776 a8320 (by decide +kernel) (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a128 a32896 ((1,3),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a128 a131200 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a32770 a131200 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a128 a524416 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a32776 a524416 (by decide +kernel) (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a128 a2097280 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a32776 a2097280 (by decide +kernel) (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a128 a8388736 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32896 a8388736 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a128 a33554560 ((3,0),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a128 a134217856 ((3,1),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a128 a536871040 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217856 a536871040 (by decide +kernel) (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a128 a2147483776 ((3,3),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a128 a8589934720 ((4,0),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a128 a34359738496 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738496) (by decide +kernel) (transport p5_40123 p4_1302 a2050 a34359738496 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a128 a137438953600 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 3 (↑a137438953600) (by decide +kernel) (transport p5_40123 p4_2301 a2050 a137438953600 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a128 a549755814016 ((4,3),false) (by decide +kernel) (by decide +kernel) r99)

def a8 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false)}

def a520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false)}

def a131080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false)}

def a524296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false)}

def a2097160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false)}

def a8388616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false)}

def a34359738376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false)}

def a137438953480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false)}

theorem r132 : RobS (insert first (PHP 5 4)) 4 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8 a10 (by decide +kernel) r108)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8 a10 ((0,0),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a8 a8 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8 a40 ((0,2),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a8 a136 ((0,3),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a8 a520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2050 a520 (by decide +kernel) (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a8 a2056 ((1,1),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a8 a8200 ((1,2),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a8 a32776 ((1,3),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a8 a131080 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2050 a131080 (by decide +kernel) (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a8 a524296 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2056 a524296 (by decide +kernel) (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8 a2097160 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8200 a2097160 (by decide +kernel) (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a8 a8388616 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32776 a8388616 (by decide +kernel) (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a8 a33554440 ((3,0),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a8 a134217736 ((3,1),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a8 a536870920 ((3,2),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a8 a2147483656 ((3,3),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a8 a8589934600 ((4,0),false) (by decide +kernel) (by decide +kernel) r104)
  · exact Or.inl (branch_weaken a8 a34359738376 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738376) (by decide +kernel) (transport p5_04123 p4_1023 a514 a34359738376 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a8 a137438953480 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 3 (↑a137438953480) (by decide +kernel) (transport p5_04123 p4_1203 a2050 a137438953480 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a8 a549755813896 ((4,3),false) (by decide +kernel) (by decide +kernel) r101)

def a2 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false)}

def a34 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false)}

def a8194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false)}

def a131074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false)}

def a524290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false)}

def a2097154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false)}

def a8388610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false)}

def a536870914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false)}

def a34359738370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false)}

def a137438953474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false)}

theorem r133 : RobS (insert first (PHP 5 4)) 4 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2 a10 (by decide +kernel) r108)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2 a2 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a2 a34 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a10 a34 (by decide +kernel) (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2 a130 ((0,3),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a2 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a2 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a2 a8194 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2050 a8194 (by decide +kernel) (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a2 a32770 ((1,3),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a2 a131074 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a514 a131074 (by decide +kernel) (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a2 a524290 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2050 a524290 (by decide +kernel) (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a2 a2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a2050 a2097154 (by decide +kernel) (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a2 a8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32770 a8388610 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2 a33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a2 a134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a2 a536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217730 a536870914 (by decide +kernel) (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2 a2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a2 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a2 a34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738370) (by decide +kernel) (transport p5_04123 p4_0123 a2050 a34359738370 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 3 (↑a137438953474) (by decide +kernel) (transport p5_04123 p4_0213 a2050 a137438953474 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) r102)

def a0 : Finset (Literal (Fin 5 × Fin 4)) := ∅

def a32 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false)}

def a512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false)}

def a2048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false)}

def a8192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false)}

def a32768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false)}

def a131072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false)}

def a524288 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false)}

def a2097152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false)}

def a8388608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false)}

def a536870912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false)}

def a34359738368 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false)}

def a137438953472 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false)}

theorem r134 : RobS (insert first (PHP 5 4)) 5 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 4 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a0 a2 (by decide +kernel) r133)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a0 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a0 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a0 a32 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8 a32 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a0 a128 ((0,3),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a0 a512 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2 a512 (by decide +kernel) (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a0 a2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8 a2048 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a0 a8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8 a8192 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a0 a32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a128 a32768 (by decide +kernel) (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a0 a131072 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2 a131072 (by decide +kernel) (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a0 a524288 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8 a524288 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a0 a2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8 a2097152 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a0 a8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a128 a8388608 (by decide +kernel) (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a0 a33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a0 a134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a0 a536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217728 a536870912 (by decide +kernel) (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a0 a2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a0 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a0 a34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 4 (↑a34359738368) (by decide +kernel) (transport p5_40123 p4_1023 a2 a34359738368 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 4 (↑a137438953472) (by decide +kernel) (transport p5_40123 p4_2013 a2 a137438953472 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) r126)

#print axioms r134

end RUPResearch.KernelDominance2
