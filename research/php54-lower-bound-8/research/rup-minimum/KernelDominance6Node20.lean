import KernelDominance6Node19

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a584115552264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false),((4,3),false)}

def a584115552266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false),((4,3),false)}

def a584115552296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false),((4,3),false)}

def a584115552776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,1),false),((4,3),false)}

def a584115554312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,1),false),((4,3),false)}

def a584115560456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false),((4,3),false)}

def a584115585032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,1),false),((4,3),false)}

def a584115683336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false),((4,3),false)}

def a584117649416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false),((4,3),false)}

def a584149106696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false),((4,3),false)}

def a584652423176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a661963939880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r320 : RobS (insert first (PHP 5 4)) 2 (↑a584115552264 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a584115552264 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584115552264 a584115552266 (by decide +kernel) (cube_mono a584115552266 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584115552264 a584115552266 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552266 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584115552264 a584115552264 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584115552264 a584115552296 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552296 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584115552264 a584115552392 ((0,3),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a584115552264 a584115552776 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552776 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584115552264 a584115554312 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115554312 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a584115552264 a584115560456 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115560456 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584115552264 a584115585032 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115585032 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584115552264 a584115683336 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683336 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a584115552264 a584116076552 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116076552 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584115552264 a584117649416 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649416 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584115552264 a584123940872 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123940872 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584115552264 a584149106696 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106696 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a584115552264 a584249769992 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249769992 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584115552264 a584652423176 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423176 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584115552264 a586263035912 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263035912 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584115552264 a661963939880 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a584115552264 a584115552264 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584115552264 a725883159050 ((4,2),false) (by decide +kernel) (by decide +kernel) r141)
  · exact Or.inl (branch_weaken a584115552264 a584115552264 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a171798691848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false),((4,2),false)}

def a171798691850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false),((4,2),false)}

def a171798691976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false),((4,2),false)}

def a171798692360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,1),false),((4,2),false)}

def a171798693896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,1),false),((4,2),false)}

def a171798700040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false),((4,2),false)}

def a171798724616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,1),false),((4,2),false)}

def a171798822920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false),((4,2),false)}

def a171807080456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,1),false),((4,2),false)}

def a171832246280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false),((4,2),false)}

def a173946175496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a457422438536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r321 : RobS (insert first (PHP 5 4)) 2 (↑a171798691848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a171798691848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171798691848 a171798691850 (by decide +kernel) (cube_mono a171798691850 a172337668250 (by decide +kernel) r130))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171798691848 a171798691850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691850 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171798691848 a171798691848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691848 a171798691880 ((0,2),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a171798691848 a171798691976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691976 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171798691848 a171798692360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798692360 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171798691848 a171798693896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798693896 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a171798691848 a171798700040 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798700040 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171798691848 a171798724616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798724616 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171798691848 a171798822920 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798822920 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a171798691848 a171799216136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216136 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171798691848 a171800789000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800789000 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171798691848 a171807080456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080456 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a171798691848 a171832246280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246280 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a171798691848 a171932909576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909576 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171798691848 a172335562760 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335562760 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171798691848 a173946175496 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175496 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a171798691848 a457422438536 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a171798691848 a171798691848 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691848 a171798691848 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691848 a725883159050 ((4,3),false) (by decide +kernel) (by decide +kernel) r141)

def a558345748482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,3),false)}

def a558345748490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,3),false)}

def a558345748514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,3),false)}

def a558345748994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false),((4,3),false)}

def a558346272770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false),((4,3),false)}

def a558479966210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a661963939874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713099315210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r322 : RobS (insert first (PHP 5 4)) 2 (↑a558345748482 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345748482 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748482 a558345748490 (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748482 a558345748490 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558345748482 a558345748514 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748514 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558345748482 a558345748610 ((0,3),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a558345748482 a558345748994 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748994 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a558345748482 a558345750530 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558345756674 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756674 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558345781250 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781250 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558345748482 a558345879554 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879554 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558345748482 a558346272770 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272770 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558347845634 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845634 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558354137090 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137090 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558345748482 a558379302914 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558345748482 a558479966210 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966210 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558882619394 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619394 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a560493232130 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748482 a661963939874 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748482 a713099315210 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146028888066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,2),false)}

def a146028888074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,2),false)}

def a146028888194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,2),false)}

def a146028888578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false),((4,2),false)}

def a146028890114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,2),false)}

def a146028896258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false),((4,2),false)}

def a146028920834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false),((4,2),false)}

def a146029412354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,2),false)}

def a146037276674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false),((4,2),false)}

def a146163105794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148176371714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a457422438530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r323 : RobS (insert first (PHP 5 4)) 2 (↑a146028888066 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146028888066 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146028888066 a146028888074 (by decide +kernel) (cube_mono a146028888074 a146567864474 (by decide +kernel) r131))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146028888066 a146028888066 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888066 a146028888074 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888074 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146028888066 a146028888098 ((0,2),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a146028888066 a146028888194 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888194 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146028888066 a146028888578 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888578 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a146028888066 a146028890114 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890114 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146028896258 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028896258 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146028888066 a146028920834 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920834 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146029019138 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019138 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146028888066 a146029412354 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412354 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146030985218 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985218 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146028888066 a146037276674 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276674 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146062442498 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442498 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146028888066 a146163105794 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105794 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146565758978 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565758978 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146028888066 a148176371714 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371714 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146028888066 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888066 a457422438530 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146028888066 a146028888066 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888066 a713099315210 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a42949672968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,1),false)}

def a42949673000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,0),false),((4,1),false)}

def a42949673096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false),((4,1),false)}

def a42949673480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,0),false),((4,1),false)}

def a42949675016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,0),false),((4,1),false)}

def a42949681160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,1),false)}

def a42949705736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,1),false)}

def a42951770120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,1),false)}

def a42958061576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,1),false)}

def a43486543880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45097156616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r324 : RobS (insert first (PHP 5 4)) 2 (↑a42949672968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42949672968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42949672968 a42949672970 (by decide +kernel) r23)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42949672968 a42949672970 ((0,0),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a42949672968 a42949672968 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672968 a42949673000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673000 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949672968 a42949673096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673096 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949672968 a42949673480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673480 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42949672968 a42949675016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949675016 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a42949672968 a42949681160 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949681160 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42949672968 a42949705736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705736 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42949672968 a42949804040 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804040 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949672968 a42950197256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197256 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42949672968 a42951770120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770120 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672968 a42958061576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061576 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672968 a42983227400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227400 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949672968 a43083890696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890696 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42949672968 a43486543880 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543880 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672968 a45097156616 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156616 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672968 a42949672968 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672968 a42949672968 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672968 a457422438536 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42949672968 a661963939880 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a42949672962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,1),false)}

def a42949672994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,1),false)}

def a42949673090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,1),false)}

def a42949673474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false),((4,1),false)}

def a42949675010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,1),false)}

def a42949681154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false),((4,1),false)}

def a42949705730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false),((4,1),false)}

def a42951770114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false),((4,1),false)}

def a42958061570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false),((4,1),false)}

def a43486543874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a45097156610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r325 : RobS (insert first (PHP 5 4)) 2 (↑a42949672962 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42949672962 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42949672962 a42949672970 (by decide +kernel) r23)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42949672962 a42949672962 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672962 a42949672970 ((0,1),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a42949672962 a42949672994 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949672994 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42949672962 a42949673090 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673090 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42949672962 a42949673474 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673474 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a42949672962 a42949675010 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949675010 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42949672962 a42949681154 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949681154 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672962 a42949705730 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705730 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672962 a42949804034 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804034 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42949672962 a42950197250 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197250 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42949672962 a42951770114 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770114 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672962 a42958061570 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061570 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672962 a42983227394 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227394 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42949672962 a43083890690 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890690 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42949672962 a43486543874 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543874 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672962 a45097156610 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156610 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672962 a42949672962 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672962 a42949672962 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672962 a457422438530 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42949672962 a661963939874 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a34359738504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false)}

def a34359739016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((4,1),false)}

def a34359740552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,1),false)}

def a34359746696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((4,1),false)}

def a34359771272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,1),false)}

def a34359869576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,1),false)}

def a34360262792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,1),false)}

def a34361835656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,1),false)}

def a34368127112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,1),false)}

def a34493956232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,1),false)}

def a34494523016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a36507222152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,1),false)}

theorem r326 : RobS (insert first (PHP 5 4)) 2 (↑a34359738504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359738504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738504 a172337668250 (by decide +kernel) r130)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738504 a172337668250 ((0,0),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a34359738504 a34359738504 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738504 a42983359145 ((0,2),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a34359738504 a34359738504 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738504 a34359739016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359739016 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a34359738504 a34359740552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740552 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a34359738504 a34359746696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746696 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359738504 a34359771272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771272 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a34359738504 a34359869576 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869576 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359738504 a34360262792 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262792 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a34359738504 a34361835656 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835656 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359738504 a34368127112 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127112 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359738504 a34393292936 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292936 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359738504 a34493956232 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956232 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a34359738504 a34896609416 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609416 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359738504 a36507222152 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222152 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359738504 a42949673096 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673096 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359738504 a34359738504 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738504 a171798691976 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691976 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359738504 a584115552392 ((4,3),false) (by decide +kernel) (by decide +kernel) r19)

def a8589934722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false)}

def a8589935234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,0),false)}

def a8589936770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,0),false)}

def a8589942914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,0),false)}

def a8589967490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,0),false)}

def a8590065794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,0),false)}

def a8590459010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,0),false)}

def a8592031874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,0),false)}

def a8598323330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,0),false)}

def a8623489154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,0),false)}

def a8623663490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a10737418370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,0),false)}

theorem r327 : RobS (insert first (PHP 5 4)) 2 (↑a8589934722 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934722 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934722 a146567864474 (by decide +kernel) r131)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a146567864474 ((0,1),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a8589934722 a43084417190 ((0,2),false) (by decide +kernel) (by decide +kernel) r142)
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a8589935234 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a8589934722 a8589936770 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936770 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8589934722 a8589942914 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942914 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934722 a8589967490 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8590065794 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065794 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r198)))
  · exact Or.inl (branch_weaken a8589934722 a8590459010 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8589934722 a8592031874 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031874 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934722 a8598323330 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323330 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8623489154 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489154 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r198)))
  · exact Or.inl (branch_weaken a8589934722 a8724152450 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8589934722 a9126805634 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805634 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934722 a10737418370 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418370 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a42949673090 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673090 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8589934722 a146028888194 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888194 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934722 a558345748610 ((4,3),false) (by decide +kernel) (by decide +kernel) r20)

def a34359738408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false)}

def a34359738920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((4,1),false)}

def a34359740456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,1),false)}

def a34359746600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,1),false)}

def a34359771176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((4,1),false)}

def a34359869480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,1),false)}

def a34360262696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,1),false)}

def a34361835560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,1),false)}

def a34368127016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((4,1),false)}

def a34393292840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((4,1),false)}

def a34493956136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,1),false)}

def a34494522920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34896609320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,1),false)}

def a36507222056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false),((4,1),false)}

theorem r328 : RobS (insert first (PHP 5 4)) 2 (↑a34359738408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359738408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738408 a586271457386 (by decide +kernel) r114)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738408 a586271457386 ((0,0),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a34359738408 a34359738408 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738408 a34359738408 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738408 a42983359145 ((0,3),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a34359738408 a34359738920 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738920 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a34359738408 a34359740456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740456 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a34359738408 a34359746600 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746600 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a34359738408 a34359771176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771176 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359738408 a34359869480 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869480 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359738408 a34360262696 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262696 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a34359738408 a34361835560 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835560 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359738408 a34368127016 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127016 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359738408 a34393292840 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292840 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359738408 a34493956136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956136 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a34359738408 a34896609320 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609320 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359738408 a36507222056 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222056 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359738408 a42949673000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673000 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359738408 a34359738408 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738408 a171798691880 ((4,2),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a34359738408 a584115552296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552296 a586271457386 (by decide +kernel) r114))

def a8589934626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false)}

def a8589935138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,0),false)}

def a8589936674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,0),false)}

def a8589942818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,0),false)}

def a8589967394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((4,0),false)}

def a8590065698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,0),false)}

def a8590458914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,0),false)}

def a8592031778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,0),false)}

def a8598323234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((4,0),false)}

def a8623489058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,0),false)}

def a8623663394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8724152354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,0),false)}

def a9126805538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,0),false)}

def a10737418274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false),((4,0),false)}

theorem r329 : RobS (insert first (PHP 5 4)) 2 (↑a8589934626 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934626 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934626 a560501653610 (by decide +kernel) r115)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934626 a8589934626 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934626 a560501653610 ((0,1),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a8589934626 a8589934626 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934626 a43084417190 ((0,3),false) (by decide +kernel) (by decide +kernel) r142)
  · exact Or.inl (branch_weaken a8589934626 a8589935138 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935138 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a8589934626 a8589936674 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936674 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8589934626 a8589942818 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942818 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a8589967394 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967394 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589934626 a8590065698 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065698 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a8589934626 a8590458914 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458914 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8589934626 a8592031778 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031778 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a8598323234 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323234 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589934626 a8623489058 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489058 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a8589934626 a8724152354 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152354 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8589934626 a9126805538 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805538 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a10737418274 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418274 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589934626 a8589934626 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934626 a42949672994 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949672994 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8589934626 a146028888098 ((4,2),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a8589934626 a558345748514 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748514 a560501653610 (by decide +kernel) r115))

def a34359738378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false)}

def a34359738890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,1),false)}

def a34359740426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,1),false)}

def a34359746570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,1),false)}

def a34359771146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,1),false)}

def a34359869450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,1),false)}

def a34360262666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,1),false)}

def a34361835530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,1),false)}

def a34368126986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,1),false)}

def a34393292810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,1),false)}

def a34493956106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,1),false)}

def a34494522890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34896609290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,1),false)}

def a36507222026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,1),false)}

theorem r330 : RobS (insert first (PHP 5 4)) 2 (↑a34359738378 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359738378 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738378 a586271457386 (by decide +kernel) r114)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738378 a34359738378 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738378 a34359738378 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738378 a586271457386 ((0,2),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a34359738378 a172337668250 ((0,3),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a34359738378 a34359738890 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738890 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359738378 a34359740426 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740426 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a34359738378 a34359746570 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746570 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359738378 a34359771146 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771146 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359738378 a34359869450 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869450 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a34359738378 a34360262666 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262666 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359738378 a34361835530 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835530 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359738378 a34368126986 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368126986 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359738378 a34393292810 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292810 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a34359738378 a34493956106 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956106 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359738378 a34896609290 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609290 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359738378 a36507222026 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222026 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359738378 a42949672970 ((4,0),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a34359738378 a34359738378 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738378 a171798691850 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691850 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359738378 a584115552266 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552266 a586271457386 (by decide +kernel) r114))

def a8589934602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false)}

def a8589935114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,0),false)}

def a8589936650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,0),false)}

def a8589942794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,0),false)}

def a8589967370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,0),false)}

def a8590065674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,0),false)}

def a8590458890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,0),false)}

def a8592031754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,0),false)}

def a8598323210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,0),false)}

def a8623489034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,0),false)}

def a8623663370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8724152330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,0),false)}

def a9126805514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,0),false)}

def a10737418250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,0),false)}

theorem r331 : RobS (insert first (PHP 5 4)) 2 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934602 a560501653610 (by decide +kernel) r115)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a560501653610 ((0,2),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a8589934602 a146567864474 ((0,3),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a8589934602 a8589935114 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a8589934602 a8589936650 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8589942794 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934602 a8589967370 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589934602 a8590065674 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a8589934602 a8590458890 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8592031754 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934602 a8598323210 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589934602 a8623489034 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a8589934602 a8724152330 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a9126805514 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934602 a10737418250 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418250 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a42949672970 ((4,1),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a8589934602 a146028888074 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888074 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934602 a558345748490 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r115))

def a36507222048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,1),false)}

def a36507222050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false),((4,1),false)}

def a36507222176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false),((4,1),false)}

def a36507222560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,3),false),((4,1),false)}

def a36507224096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,3),false),((4,1),false)}

def a36507230240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,3),false),((4,1),false)}

def a36507254816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,3),false),((4,1),false)}

def a36507746336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,1),false)}

def a36515610656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,3),false),((4,1),false)}

def a36540776480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false),((4,1),false)}

def a37044092960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,1),false)}

def a45097156640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r332 : RobS (insert first (PHP 5 4)) 2 (↑a36507222048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a36507222048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36507222048 a36507222050 (by decide +kernel) (cube_mono a36507222050 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36507222048 a36507222050 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222050 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a36507222048 a36507222056 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222056 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a36507222048 a36507222048 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507222048 a36507222176 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222176 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36507222048 a36507222560 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36507230210 a36507222560 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a36507222048 a36507224096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507224096 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36507222048 a36507230240 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507230240 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507222048 a36507254816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507254816 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a36507222048 a36507353120 ((2,0),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a36507222048 a36507746336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507746336 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36507222048 a36509319200 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509319200 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507222048 a36515610656 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515610656 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a36507222048 a36540776480 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776480 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a36507222048 a36641439776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641439776 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36507222048 a37044092960 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044092960 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a36507222048 a36507222048 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507222048 a45097156640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156640 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507222048 a36507222048 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507222048 a173946175520 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175520 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507222048 a586263035936 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263035936 a586271457386 (by decide +kernel) r114))

def a10737418272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,0),false)}

def a10737418280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false),((4,0),false)}

def a10737418400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false),((4,0),false)}

def a10737418784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,3),false),((4,0),false)}

def a10737420320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,3),false),((4,0),false)}

def a10737426464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,3),false),((4,0),false)}

def a10737451040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,3),false),((4,0),false)}

def a10737549344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,0),false)}

def a10745806880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,3),false),((4,0),false)}

def a10871636000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a11274289184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r333 : RobS (insert first (PHP 5 4)) 2 (↑a10737418272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10737418272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737418272 a10737418274 (by decide +kernel) (cube_mono a10737418274 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737418272 a10737418274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418274 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a10737418272 a10737418280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418280 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a10737418272 a10737418272 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418272 a10737418400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418400 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10737418272 a10737418784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418784 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10737418272 a10737420320 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10737426440 a10737420320 (by decide +kernel) (by decide +kernel) r71))
  · exact Or.inl (branch_weaken a10737418272 a10737426464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737426464 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418272 a10737451040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451040 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a10737418272 a10737549344 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549344 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10737418272 a10737942560 ((2,1),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a10737418272 a10739515424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515424 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418272 a10745806880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806880 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a10737418272 a10770972704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972704 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10737418272 a10871636000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636000 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a10737418272 a11274289184 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289184 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a10737418272 a10737418272 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418272 a10737418272 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418272 a45097156640 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156640 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418272 a148176371744 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371744 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418272 a560493232160 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232160 a560501653610 (by decide +kernel) r115))

def a2147483808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false)}

def a2147484320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((3,3),false)}

def a2147485856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((3,3),false)}

def a2147492000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147516576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,3),false)}

def a2147614880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,3),false)}

def a2148008096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,3),false)}

def a2149580960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,3),false)}

def a2155872416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,3),false)}

theorem r334 : RobS (insert first (PHP 5 4)) 2 (↑a2147483808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147483808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483808 a36641966246 (by decide +kernel) r144)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483808 a36641966246 ((0,0),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a2147483808 a10771104425 ((0,1),false) (by decide +kernel) (by decide +kernel) r151)
  · exact Or.inl (branch_weaken a2147483808 a2147483808 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483808 a2147483808 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483808 a2147484320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484320 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a2147483808 a2147485856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485856 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a2147483808 a2147492000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492000 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a2147483808 a2147516576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516576 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483808 a2147614880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614880 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147483808 a2148008096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008096 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147483808 a2149580960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580960 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483808 a2155872416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872416 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a2147483808 a2181038240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038240 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147483808 a2281701536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701536 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147483808 a2684354720 ((3,2),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a2147483808 a2147483808 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483808 a10737418400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418400 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147483808 a36507222176 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222176 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147483808 a139586437280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437280 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483808 a551903297696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297696 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))

def a2147483784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false)}

def a2147484296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,3),false)}

def a2147485832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,3),false)}

def a2147491976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147516552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,3),false)}

def a2147614856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,3),false)}

def a2148008072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,3),false)}

def a2149580936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,3),false)}

def a2155872392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,3),false)}

def a10737418376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,0),false)}

def a139586437256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,2),false)}

theorem r335 : RobS (insert first (PHP 5 4)) 2 (↑a2147483784 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147483784 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483784 a140125413530 (by decide +kernel) r135)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483784 a140125413530 ((0,0),false) (by decide +kernel) (by decide +kernel) r135)
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a10771104425 ((0,2),false) (by decide +kernel) (by decide +kernel) r151)
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a2147484296 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484296 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2147483784 a2147485832 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485832 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2147483784 a2147491976 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491976 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2147483784 a2147516552 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516552 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a2147614856 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614856 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147483784 a2148008072 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008072 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a2149580936 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580936 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147483784 a2155872392 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872392 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2147483784 a2181038216 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038216 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147483784 a2281701512 ((3,1),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a2147483784 a2684354696 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354696 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a10737418376 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418376 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147483784 a36507222152 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222152 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a139586437256 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437256 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147483784 a551903297672 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297672 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))

#print axioms r335

end RUPResearch.KernelDominance6
