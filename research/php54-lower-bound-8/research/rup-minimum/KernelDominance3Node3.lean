import KernelDominance3Node2

namespace RUPResearch.KernelDominance3

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false)}

def a10250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false)}

def a34826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,3),false)}

def a133130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false)}

def a526346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false)}

def a2099210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false)}

def a8390666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false)}

def a536872970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false)}

def a2147485706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,3),false)}

def a34359740426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,1),false)}

def a137438955530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,2),false)}

def a549755815946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,3),false)}

theorem r48 : RobS (insert first (PHP 5 4)) 2 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2058 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2058 a2058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a2058 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a551911721066 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2058 a137977931930 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2058 a2570 ((1,0),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a2058 a2058 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a10250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10250 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a34826 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34826 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a133130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a526346 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a2099210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a8390666 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a33556490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a134219786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a536872970 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a2147485706 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147485706) (by decide +kernel) (transport p5_01324 p4_1032 a2097674 a2147485706 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2058 a8589936650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a34359740426 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740426) (by decide +kernel) (transport p5_01423 p4_1023 a131594 a34359740426 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2058 a137438955530 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438955530) (by decide +kernel) (transport p5_01423 p4_1023 a2097674 a137438955530 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2058 a549755815946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549755822088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,3),false)}

def a549755822090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,3),false)}

def a549755822120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,3),false)}

def a549755822600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((4,3),false)}

def a549755824136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755854856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,3),false)}

def a549755953160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549756346376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((4,3),false)}

def a549757919240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549764210696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,3),false)}

def a549890039816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((4,3),false)}

def a551903305736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,3),false)}

def a551911727210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a558345756680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,3),false)}

def a584115560456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false),((4,3),false)}

def a584250336776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a687194775560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false),((4,3),false)}

theorem r49 : RobS (insert first (PHP 5 4)) 2 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755822088 a549755822090 (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755822088 a549755822090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822088 a549755822120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822120 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549755822216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822216 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549755822600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822600 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549755824136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824136 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822088 a549755854856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755854856 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549755953160 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a549757913090 a549755953160 (by decide +kernel) (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a549755822088 a549756346376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756346376 a584250336776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250336776) (by decide +kernel) (transport p5_14023 p4_3021 a551911719530 a584250336776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549757919240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919240 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549764210696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210696 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549789376520 ((3,0),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a549755822088 a549890039816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890039816 a584250336776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250336776) (by decide +kernel) (transport p5_14023 p4_3021 a551911719530 a584250336776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a550292693000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292693000 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a551903305736 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551903305736) (by decide +kernel) (transport p5_34012 p4_3120 a537395714 a551903305736 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a549755822088 a558345756680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756680 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a584115560456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115560456) (by decide +kernel) (transport p5_40123 p4_1320 a2097674 a584115560456 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755822088 a687194775560 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687194775560) (by decide +kernel) (transport p5_41023 p4_2310 a2097674 a687194775560 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755815938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,3),false)}

def a549755815970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,3),false)}

def a549755816450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,3),false)}

def a549755824130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755848706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,3),false)}

def a549755947010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,3),false)}

def a549756340226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,3),false)}

def a549764204546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,3),false)}

def a549789370370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,3),false)}

def a551903299586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,3),false)}

def a584115554306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,3),false)}

def a687194769410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false),((4,3),false)}

theorem r50 : RobS (insert first (PHP 5 4)) 2 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755815938 a549755815946 (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755815946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755815970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815970 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755816066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755816450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816450 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755824130 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824130 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755848706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755848706 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755947010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947010 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549755815938 a549756340226 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549757913090 ((2,2),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a549755815938 a549764204546 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549789370370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789370370 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549755815938 a549890033666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a550292686850 ((3,2),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a549755815938 a551903299586 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551903299586) (by decide +kernel) (transport p5_34012 p4_3012 a537395714 a551903299586 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a549755815938 a558345750530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a584115554306 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115554306) (by decide +kernel) (transport p5_41023 p4_1302 a2097674 a584115554306 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755815938 a687194769410 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687194769410) (by decide +kernel) (transport p5_40123 p4_2301 a8396810 a687194769410 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2149582850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false)}

def a8589942792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false)}

def a8589942824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,0),false)}

def a8589942920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((4,0),false)}

def a8589943304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((4,0),false)}

def a8589944840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((4,0),false)}

def a8590073864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,0),false)}

def a8590467080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((4,0),false)}

def a8592039944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,0),false)}

def a8623497224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false)}

def a8623628969 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false)}

def a8724160520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((4,0),false)}

def a10737426440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,0),false)}

def a42949681160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,1),false)}

def a146028896264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,2),false)}

theorem r51 : RobS (insert first (PHP 5 4)) 2 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589942792 a8589942794 (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589942792 a8589942794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589942824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942824 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8589942792 a8589942920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942920 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8589943304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589943304 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8589944840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589944840 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589975560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975560 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8590073864 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073864 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8589942792 a8590467080 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590467080 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8592039944 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039944 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8598331400 ((2,3),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a8589942792 a8623497224 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8589942792 a8724160520 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724160520 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a9126813704 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813704 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a10737426440 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a10737426440) (by decide +kernel) (transport p5_40132 p4_0123 a2149582850 a10737426440 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a42949681160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949681160) (by decide +kernel) (transport p5_40123 p4_1023 a2097674 a42949681160 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589942792 a146028896264 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146028896264) (by decide +kernel) (transport p5_41023 p4_2013 a2097674 a146028896264 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589942792 a558345756680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756680 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false)}

def a33290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false)}

def a8389130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,3),false)}

def a536871434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,2),false)}

def a2147484170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,3),false)}

def a34359738890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,1),false)}

def a137438953994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,2),false)}

def a549755814410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,3),false)}

theorem r52 : RobS (insert first (PHP 5 4)) 2 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a522 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a522 a522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a522 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24))
  · exact Or.inl (branch_weaken a522 a137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a522 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a2570 ((1,1),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a522 a8714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8714 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33290 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097674 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389130 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a522 a134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871434 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147484170) (by decide +kernel) (transport p5_01324 p4_0132 a2097674 a2147484170 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a522 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a522 a34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359738890) (by decide +kernel) (transport p5_01423 p4_0123 a524810 a34359738890 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a522 a137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438953994) (by decide +kernel) (transport p5_01423 p4_0123 a2097674 a137438953994 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a522 a549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814410 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))

def a33562632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false)}

def a33562664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false)}

def a33562760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false)}

def a33563144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false)}

def a33564680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false)}

def a33595400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false)}

def a33693704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false)}

def a34086920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false)}

def a35659784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false)}

def a570433544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false)}

def a2181046280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false)}

def a34393301000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false)}

def a137472516104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false)}

theorem r53 : RobS (insert first (PHP 5 4)) 2 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33562632 a33562634 (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33562632 a33562634 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33562664 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562664 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33562632 a33562760 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562760 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33563144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33563144 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33564680 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33564680 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33595400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33693704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33562632 a34086920 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086920 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a35659784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a41951240 ((2,3),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a33562632 a33562632 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a167780360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a570433544 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433544 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a2181046280 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2181046280) (by decide +kernel) (transport p5_30124 p4_0312 a8396810 a2181046280 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a33562632 a8623497224 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33562632 a34393301000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393301000) (by decide +kernel) (transport p5_04312 p4_1023 a537395714 a34393301000 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33562632 a137472516104 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137472516104) (by decide +kernel) (transport p5_14302 p4_2013 a537395714 a137472516104 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33562632 a549789376520 ((4,3),false) (by decide +kernel) (by decide +kernel) r8)

def a536903688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false)}

def a536903690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,2),false)}

def a536903720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,2),false)}

def a536904200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,2),false)}

def a536905736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,2),false)}

def a536911880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,2),false)}

def a537034760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a537427976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,2),false)}

def a539000840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,2),false)}

def a545292296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,2),false)}

def a570458120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,2),false)}

def a2684387336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((3,3),false)}

def a34896642056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,1),false)}

def a137975857160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,2),false)}

theorem r54 : RobS (insert first (PHP 5 4)) 2 (↑a536903688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536903688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536903688 a536903690 (by decide +kernel) (cube_mono a536903690 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536903688 a536903690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903690 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a536903720 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903720 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536903816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903816 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536904200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536904200 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536905736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905736 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536911880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536911880 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a537034760 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a545261570 a537034760 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a536903688 a537427976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537427976 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a539000840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000840 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a545292296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292296 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a570458120 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458120 a551542620296 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a536903688 a671121416 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121416 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a2684387336 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2684387336) (by decide +kernel) (transport p5_31024 p4_3210 a2097674 a2684387336 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a536903688 a9126838280 ((4,0),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a536903688 a34896642056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896642056) (by decide +kernel) (transport p5_04312 p4_1230 a537395714 a34896642056 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536903688 a137975857160 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137975857160) (by decide +kernel) (transport p5_34012 p4_2130 a537395714 a137975857160 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536903688 a550292717576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717576 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a536872962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false)}

def a536872994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,2),false)}

def a536873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,2),false)}

def a536873474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,2),false)}

def a536881154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,2),false)}

def a536905730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false)}

def a537004034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,2),false)}

def a537397250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false)}

def a538970114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false)}

def a570427394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,2),false)}

def a671090690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,2),false)}

def a2684356610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false)}

def a9126807554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,0),false)}

def a9160534274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a34896611330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,1),false)}

def a35031353510 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a137975826434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false)}

def a137977960994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r55 : RobS (insert first (PHP 5 4)) 2 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536872962 a536872970 (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536872962 a536872962 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536872970 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536872994 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872994 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536873090 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873090 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536873474 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873474 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536881154 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536881154 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536905730 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905730 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a537004034 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537004034 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8757838505 a9160534274 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a537397250 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397250 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a538970114 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a545261570 ((2,3),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a536872962 a570427394 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427394 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a671090690 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090690 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a2684356610 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2684356610) (by decide +kernel) (transport p5_30124 p4_2301 a8396810 a2684356610 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a536872962 a9126807554 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807554 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8757838505 a9160534274 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a34896611330 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896611330) (by decide +kernel) (transport p5_14032 p4_1023 a537395714 a34896611330 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536872962 a137975826434 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137975826434) (by decide +kernel) (transport p5_34012 p4_2013 a537395714 a137975826434 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536872962 a550292686850 ((4,3),false) (by decide +kernel) (by decide +kernel) r9)

def a33587208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false)}

def a33587240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,0),false)}

def a33587720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,0),false)}

def a33589256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,0),false)}

def a33718280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false)}

def a34111496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,0),false)}

def a35684360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false)}

def a41975816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,0),false)}

def a2181070856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,3),false)}

def a34393325576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,1),false)}

def a137472540680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,2),false)}

theorem r56 : RobS (insert first (PHP 5 4)) 2 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33587208 a33587210 (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33587208 a33587210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33587240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587240 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33587336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a33587208 a33587720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587720 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33589256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33589256 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33587208 a33595400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33718280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718280 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33587208 a34111496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111496 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a35684360 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a41951240 a35684360 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a33587208 a41975816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975816 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a167804936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a570458120 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458120 a551542620296 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a33587208 a2181070856 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2181070856) (by decide +kernel) (transport p5_31024 p4_3012 a2097674 a2181070856 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a33587208 a8623521800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33587208 a34393325576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393325576) (by decide +kernel) (transport p5_04312 p4_1032 a537395714 a34393325576 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33587208 a137472540680 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137472540680) (by decide +kernel) (transport p5_30412 p4_0123 a2149582850 a137472540680 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a33587208 a549789401096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401096 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134250498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false)}

def a134250530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,1),false)}

def a134251010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((3,1),false)}

def a134252546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,1),false)}

def a134258690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,1),false)}

def a134381570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((3,1),false)}

def a134774786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,1),false)}

def a136347650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false)}

def a142639106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,1),false)}

def a671121410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,2),false)}

def a2281734146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,3),false)}

def a8724185090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,0),false)}

def a34493988866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,1),false)}

def a137573203970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,2),false)}

theorem r57 : RobS (insert first (PHP 5 4)) 2 (↑a134250498 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134250498 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134250498 a134250506 (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134250498 a134250498 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a134250506 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134250530 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250530 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134250626 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134251010 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134251010 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134252546 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134252546 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134258690 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134258690 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134250498 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a134381570 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381570 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134250498 a134774786 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774786 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a136347650 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a545261570 a136347650 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a134250498 a142639106 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639106 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a167804930 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a134250498 a134250498 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a671121410 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121410 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a134250498 a2281734146 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2281734146) (by decide +kernel) (transport p5_31024 p4_3102 a2097674 a2281734146 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a134250498 a8724185090 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185090 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134250498 a34493988866 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493988866) (by decide +kernel) (transport p5_34012 p4_1032 a537395714 a34493988866 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a134250498 a137573203970 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137573203970) (by decide +kernel) (transport p5_03412 p4_0123 a2149582850 a137573203970 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a134250498 a549890064386 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064386 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8396808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false)}

def a8396840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,3),false)}

def a8396936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false)}

def a8397320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,3),false)}

def a8398856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,3),false)}

def a8429576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,3),false)}

def a8527880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false)}

def a8921096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,3),false)}

def a10493960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((2,3),false)}

def a142614536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,1),false)}

def a545267720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,2),false)}

def a2155880456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,3),false)}

def a34368135176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,1),false)}

def a34504845320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137447350280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,2),false)}

def a137985925160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

theorem r58 : RobS (insert first (PHP 5 4)) 2 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8396808 a8396810 (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8396808 a8396810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8396840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396840 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a8396936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396936 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a8397320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8397320 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a8398856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398856 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8429576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8429576 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a8527880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527880 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a8921096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921096 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a10493960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10493960 a34504845320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504845320) (by decide +kernel) (transport p5_21034 p4_2031 a551911719530 a34504845320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a41951240 ((3,0),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a8396808 a142614536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142614536 a34504845320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504845320) (by decide +kernel) (transport p5_21034 p4_2031 a551911719530 a34504845320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a545267720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267720 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a2155880456 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2155880456) (by decide +kernel) (transport p5_23014 p4_3120 a537395714 a2155880456 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8396808 a8598331400 ((4,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a8396808 a34368135176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368135176) (by decide +kernel) (transport p5_04123 p4_1230 a537395714 a34368135176 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8396808 a137447350280 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137447350280) (by decide +kernel) (transport p5_14023 p4_2130 a537395714 a137447350280 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8396808 a549764210696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210696 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01234 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8390658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false)}

def a8390690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false)}

def a8390786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false)}

def a8391170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false)}

def a8398850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false)}

def a8423426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false)}

def a8521730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false)}

def a8914946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false)}

def a10487810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false)}

def a41945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false)}

def a142608386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false)}

def a2155874306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,3),false)}

def a8598325250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false)}

def a8634567170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a34368129026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false)}

def a34502871206 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a137447344130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false)}

theorem r59 : RobS (insert first (PHP 5 4)) 2 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8390658 a8390666 (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8390658 a8390658 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8390666 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390690 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390690 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390786 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390786 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8391170 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8391170 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8398850 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398850 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8423426 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8423426 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8521730 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521730 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8914946 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8914946 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a10487810 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a41945090 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41945090 a8634567170 (by decide +kernel) (learned_transport p5_21034 p4_0123 first a8623622825 a8634567170 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8390658 a142608386 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608386 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a545261570 ((3,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a8390658 a2155874306 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2155874306) (by decide +kernel) (transport p5_23014 p4_3012 a537395714 a2155874306 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8390658 a8598325250 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598325250 a8634567170 (by decide +kernel) (learned_transport p5_21034 p4_0123 first a8623622825 a8634567170 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8390658 a34368129026 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368129026) (by decide +kernel) (transport p5_14023 p4_1032 a537395714 a34368129026 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8390658 a137447344130 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137447344130) (by decide +kernel) (transport p5_01423 p4_0123 a2149582850 a137447344130 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a8390658 a549764204546 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2099202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false)}

def a2099234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false)}

def a2099330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false)}

def a2099714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false)}

def a2107394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false)}

def a2131970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false)}

def a2230274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false)}

def a2623490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false)}

def a35653634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false)}

def a136316930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false)}

def a8592033794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false)}

def a8625760514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a34361837570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false)}

def a34496579750 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a137441052674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false)}

theorem r60 : RobS (insert first (PHP 5 4)) 2 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099202 a2099210 (by decide +kernel) (cube_mono a2099210 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099202 a2099202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099330 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099714 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2107394 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623490 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653634 a8625760514 (by decide +kernel) (learned_transport p5_12034 p4_0213 first a8623622825 a8625760514 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a2099202 a136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2149582850) (by decide +kernel) RUPResearch.KernelBase.r22))
  · exact Or.inl (branch_weaken a2099202 a8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033794 a8625760514 (by decide +kernel) (learned_transport p5_12034 p4_0213 first a8623622825 a8625760514 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a2099202 a34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361837570) (by decide +kernel) (transport p5_14023 p4_1023 a537395714 a34361837570 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2099202 a137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137441052674) (by decide +kernel) (transport p5_24013 p4_2013 a537395714 a137441052674 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2099202 a549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) r11)

def a551542620288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542620320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542620800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542622336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542628480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542751360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551543144576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551544717440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a585902358656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

def a688981573760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

theorem r61 : RobS (insert first (PHP 5 4)) 2 (↑a551542620288 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551542620288 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551542620288 a551542620290 (by decide +kernel) r15)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551542620288 a551542620290 ((0,0),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a551542620288 a551542620296 ((0,1),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a551542620288 a551542620320 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551542620296 a551542620320 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542620800 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551542620290 a551542620800 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a551542620288 a551542622336 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551542620296 a551542622336 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a551542620288 a551542628480 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a551542620296 a551542628480 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542751360 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551542620290 a551542751360 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a551542620288 a551543144576 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551542620296 a551543144576 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a551542620288 a551544717440 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a551542620296 a551544717440 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551542620288 a551542620288 ((3,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a560132554880 ((4,0),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a551542620288 a585902358656 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551542620288 a688981573760 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8623620777 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false)}

def a8624145065 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8625717929 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8632009385 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a10771104425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a42983359145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a146062574249 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

theorem r62 : RobS (insert first (PHP 5 4)) 2 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623620777 a8623622825 (by decide +kernel) r20)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623620777 a8623620777 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623622825 ((1,1),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a8623620777 a8623628969 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8623620777 a8623653545 ((1,3),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8624145065 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8623622825 a8624145065 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8623620777 a8625717929 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a8623622825 a8625717929 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8623620777 a8632009385 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8623653545 a8632009385 (by decide +kernel) (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8757838505 ((3,1),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a8623620777 a9160491689 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8757838505 a9160491689 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a8623620777 a10771104425 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a10771104425) (by decide +kernel) (transport p5_03124 p4_3120 a551911719530 a10771104425 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a42983359145 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42983359145) (by decide +kernel) (transport p5_04123 p4_1230 a551911719530 a42983359145 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a146062574249 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146062574249) (by decide +kernel) (transport p5_04123 p4_2130 a551911719530 a146062574249 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a558379434665 ((4,3),false) (by decide +kernel) (by decide +kernel) r13)

def a551911719018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a558345748480 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false),((4,3),false)}

def a558345748488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,3),false)}

def a558345748512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false),((4,3),false)}

def a558345748992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false),((4,3),false)}

def a558345750528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false),((4,3),false)}

def a558345756672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false),((4,3),false)}

def a558345781248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false),((4,3),false)}

def a558345879552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false),((4,3),false)}

def a558346272768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,3),false)}

def a558347845632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false),((4,3),false)}

def a558354137088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false),((4,3),false)}

def a558479966208 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,3),false)}

def a558882619392 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false),((4,3),false)}

def a560493232128 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,3),false)}

def a661963939872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713099315208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r63 : RobS (insert first (PHP 5 4)) 3 (↑a558345748480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a558345748480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748480 a558345748482 (by decide +kernel) r24)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748480 a558345748482 ((0,0),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a558345748480 a558345748488 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345748512 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748512 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345748608 ((0,3),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a558345748480 a558345748992 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558345748482 a558345748992 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a558345748480 a558345750528 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750528 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345756672 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756672 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345781248 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558345748608 a558345781248 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a558345748480 a558345879552 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a558345748482 a558345879552 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a558345748480 a558346272768 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_42013 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558347845632 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845632 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_42013 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558354137088 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a558345748608 a558354137088 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a558345748480 a558379302912 ((3,0),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a558345748480 a558479966208 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558882619392 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619392 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a560493232128 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a560493232128) (by decide +kernel) (transport p5_43012 p4_3012 a522 a560493232128 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a558345748480 a558345748480 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748480 a661963939872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a558345748480 a713099315208 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a558345748480 a558345748480 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r63

end RUPResearch.KernelDominance3
