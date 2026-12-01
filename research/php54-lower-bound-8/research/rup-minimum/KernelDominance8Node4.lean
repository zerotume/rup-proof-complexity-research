import KernelDominance8Node3

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a131594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false)}

def a2282225664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false)}

def a2282225666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282225672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282225696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282225792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282226176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282227712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282233856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282258432 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282356736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((3,3),false)}

def a2284322816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a10872160256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,0),false)}

def a11425939970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a36641964032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641966246 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36642006536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a139721179136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,2),false)}

theorem r64 : RobS (insert first (PHP 5 4)) 2 (↑a2282225664 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2282225664 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2282225664 a2282225666 (by decide +kernel) (cube_mono a2282225666 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2282225664 a2282225666 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225666 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282225672 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225672 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282225696 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225696 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282225792 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225792 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282226176 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282226176 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282227712 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282227712 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282233856 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282233856 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282258432 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282258432 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282356736 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282356736 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282225664 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2282225664 a2284322816 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2284322816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2290614272 ((2,3),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a2282225664 a140025274400 ((3,0),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a2282225664 a2282225664 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2282225664 a11425939970 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425939970) (by decide +kernel) (transport p5_32014 p4_1230 a551911719530 a11425939970 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2282225664 a2282225664 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2282225664 a10872160256 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10872160256 a11425939970 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425939970) (by decide +kernel) (transport p5_32014 p4_1230 a551911719530 a11425939970 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a36641964032 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641964032) (by decide +kernel) (transport p5_32401 p4_1302 a131594 a36641964032 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2282225664 a139721179136 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139721179136 a140025274400 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a2282225664 a552038039552 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552038039552 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a168296448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false)}

def a168296450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168296456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a168296480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,1),false)}

def a168296576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,1),false)}

def a168296960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168298496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a168304640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false),((3,1),false)}

def a168329216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false),((3,1),false)}

def a170393600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176685056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a34528034816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528037030 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528077320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137607249920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549924110336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,3),false)}

def a551543144576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r65 : RobS (insert first (PHP 5 4)) 2 (↑a168296448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a168296448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a168296448 a168296450 (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a168296448 a168296450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a168296456 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296456 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a168296480 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296480 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a168296576 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296576 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a168296960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296960 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a168298496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168298496 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a168304640 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a168304640 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a168329216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a168329216 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a168427520 ((2,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a168296448 a168296448 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a170393600 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a170393600 a8768782850 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a168296448 a176685056 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176685056 a8768782850 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a168296448 a168296448 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a168296448 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a551543144576 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a168296448 a140025274400 ((3,3),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a168296448 a8758231040 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8758231040 a8768782850 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a168296448 a34528034816 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528034816) (by decide +kernel) (transport p5_32401 p4_1023 a131594 a34528034816 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a168296448 a137607249920 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137607249920 a140025274400 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a168296448 a549924110336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549924110336 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a136839168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false)}

def a136839170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((3,1),false)}

def a136841216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((3,1),false)}

def a136847360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a136871936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((3,1),false)}

def a673710080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a8726773760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a34496577536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a34496579750 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a34496620040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a137575792640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,2),false)}

def a549892653056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,3),false)}

theorem r66 : RobS (insert first (PHP 5 4)) 2 (↑a136839168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a136839168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136839168 a136839170 (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136839168 a136839170 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839176 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839176 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839200 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839296 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839680 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136841216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136841216 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136847360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136847360 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136871936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136871936 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a552044494976 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a136839168 a136839168 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a136839168 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a8768782850 ((2,3),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a136839168 a170393600 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a170393600 a8768782850 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a136839168 a136839168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a673710080 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a673710080) (by decide +kernel) (transport p5_23014 p4_1203 a2570 a673710080 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a136839168 a2284322816 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2284322816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a8726773760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726773760 a8768782850 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a136839168 a34496577536 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496577536) (by decide +kernel) (transport p5_23401 p4_1203 a131594 a34496577536 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a136839168 a137575792640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575792640 a140025274400 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a136839168 a549892653056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892653056 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a143130624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false)}

def a143130626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,1),false)}

def a143131136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((3,1),false)}

def a143132672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((3,1),false)}

def a143138816 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((3,1),false)}

def a143163392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((3,1),false)}

def a680001536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a8733065216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a34502868992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a34502871206 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a34502911496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a137582084096 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a138120142880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a549898944512 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,3),false)}

def a713644574728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((3,2),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r67 : RobS (insert first (PHP 5 4)) 2 (↑a143130624 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a143130624 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a143130624 a143130626 (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a143130624 a143130626 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143130632 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130632 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a143130624 a143130656 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130656 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143130752 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130752 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143131136 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a143131136 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12043 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143132672 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143132672 a713644574728 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a143130624 a143138816 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a143138816 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12043 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143163392 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a143163392 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12043 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a138120142880 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23014 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a143130624 a143130624 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a8768782850 ((2,2),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a143130624 a143130624 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a176685056 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176685056 a8768782850 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a143130624 a143130624 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a680001536 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a680001536) (by decide +kernel) (transport p5_32014 p4_1230 a8714 a680001536 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a143130624 a2290614272 ((3,3),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a143130624 a8733065216 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8733065216 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a143130624 a34502868992 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502868992) (by decide +kernel) (transport p5_23401 p4_1302 a131594 a34502868992 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a143130624 a137582084096 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137582084096 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a143130624 a549898944512 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898944512 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))

def a134873088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false)}

def a134873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,1),false)}

def a134875136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a134881280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,1),false)}

def a134905856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,1),false)}

def a671744000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((3,2),false)}

def a8724807680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,0),false)}

def a34494611456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494613670 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494653960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a137573826560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a549890686976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a713099446280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r68 : RobS (insert first (PHP 5 4)) 2 (↑a134873088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134873088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134873088 a134873090 (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134873088 a134873090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873096 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873120 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873216 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873600 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134875136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134875136 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134881280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134881280 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134905856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134905856 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873088 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a134873088 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a552044494976 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134873088 a138120142880 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23014 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134873088 a168427520 ((3,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a134873088 a134873088 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a671744000 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a671744000) (by decide +kernel) (transport p5_23014 p4_1023 a8714 a671744000 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a134873088 a2282356736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282356736 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a8724807680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724807680 a713099446280 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024881184 a713099446280 (by decide +kernel) (by decide +kernel) r40)))
  · exact Or.inl (branch_weaken a134873088 a34494611456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494611456) (by decide +kernel) (transport p5_23401 p4_1023 a131594 a34494611456 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134873088 a137573826560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573826560 a138120142880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23014 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a549890686976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890686976 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a524810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,1),false)}

def a2290089984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false)}

def a2290089986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290089992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290090016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290090112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290090496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290092032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290098176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290122752 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290221056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((3,3),false)}

def a2292187136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((3,3),false)}

def a10880024576 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a11433804290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a36649828352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652320776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139729043456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,2),false)}

theorem r69 : RobS (insert first (PHP 5 4)) 2 (↑a2290089984 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2290089984 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2290089984 a2290089986 (by decide +kernel) (cube_mono a2290089986 a552045936746 (by decide +kernel) r43))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2290089984 a2290089986 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089986 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a2290089984 a2290089992 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089992 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a2290089984 a2290090016 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090016 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2290089984 a2290090112 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090112 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a2290089984 a2290090496 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090496 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a2290089984 a2290092032 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290092032 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a2290089984 a2290098176 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290098176 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2290089984 a2290122752 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290122752 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a2290089984 a2290221056 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290221056 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2290089984 a2290614272 ((2,1),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a2290089984 a2292187136 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2292187136 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a174392877088 ((3,0),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a11433804290 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11433804290) (by decide +kernel) (transport p5_32014 p4_3120 a551911719530 a11433804290 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a10880024576 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10880024576 a11433804290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11433804290) (by decide +kernel) (transport p5_32014 p4_3120 a551911719530 a11433804290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2290089984 a36649828352 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36649828352) (by decide +kernel) (transport p5_34201 p4_1302 a524810 a36649828352 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2290089984 a139729043456 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139729043456 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2290089984 a552045903872 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552045903872 a552045936746 (by decide +kernel) r43))

def a2097674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,2),false)}

def a2189426688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false)}

def a2189426690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189426696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189426720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189426816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189427200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189428736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189434880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189459456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189950976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((3,3),false)}

def a2191523840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((3,3),false)}

def a36549165056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a37153671176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a139628380160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,2),false)}

theorem r70 : RobS (insert first (PHP 5 4)) 2 (↑a2189426688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2189426688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2189426688 a2189426690 (by decide +kernel) (cube_mono a2189426690 a551945273450 (by decide +kernel) r44))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2189426688 a2189426690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426690 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a2189426688 a2189426696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426696 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a2189426688 a2189426720 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426720 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2189426688 a2189426816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426816 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2189426688 a2189427200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189427200 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2189426688 a2189428736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189428736 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2189426688 a2189434880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189434880 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2189426688 a2189459456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189459456 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a2189426688 a2189557760 ((2,0),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2189426688 a2189950976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189950976 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a2189426688 a2191523840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2191523840 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a174392877088 ((3,1),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a2189426688 a37153671176 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37153671176) (by decide +kernel) (transport p5_32014 p4_3021 a551911719530 a37153671176 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a10779361280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10779361280 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a2189426688 a36549165056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36549165056) (by decide +kernel) (transport p5_32401 p4_3012 a2097674 a36549165056 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2189426688 a139628380160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139628380160 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2189426688 a551945240576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551945240576 a551945273450 (by decide +kernel) r44))

def a2156396544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false)}

def a2156396546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156397056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156398592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156404736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156429312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((3,3),false)}

def a2693267456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((3,3),false)}

def a10746331136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,0),false)}

def a36516134912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,1),false)}

def a139595350016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a140133408800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a551912210432 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912237696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r71 : RobS (insert first (PHP 5 4)) 2 (↑a2156396544 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2156396544 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2156396544 a2156396546 (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r51))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2156396544 a2156396546 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2156396544 a2156396552 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396552 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2156396544 a2156396576 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396576 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2156396544 a2156396672 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396672 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2156396544 a2156397056 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156397056 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2156396544 a2156398592 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156398592 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2156396544 a2156404736 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156404736 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2156396544 a2156429312 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156429312 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2156396544 a140133408800 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140133408800) (by decide +kernel) (transport p5_23014 p4_3012 a551911719530 a140133408800 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a10782048770 ((2,2),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a2189950976 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189950976 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a2156396544 a2290614272 ((3,1),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a2156396544 a2693267456 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2693267456) (by decide +kernel) (transport p5_23014 p4_3120 a8714 a2693267456 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a10746331136 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10746331136 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a2156396544 a36516134912 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36516134912) (by decide +kernel) (transport p5_24301 p4_1302 a524810 a36516134912 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2156396544 a139595350016 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139595350016 a140133408800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140133408800) (by decide +kernel) (transport p5_23014 p4_3012 a551911719530 a140133408800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2156396544 a551912210432 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551912210432 a551912243306 (by decide +kernel) r51))

def a167903232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false)}

def a167903234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false),((3,1),false)}

def a167903240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a167903264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,1),false)}

def a167903360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,1),false)}

def a167903744 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false),((3,1),false)}

def a167905280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a167911424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false),((3,1),false)}

def a167936000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false),((3,1),false)}

def a170000384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,1),false)}

def a176291840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,1),false)}

def a34527641600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538391560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606856704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923717120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,3),false)}

def a551542751360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r72 : RobS (insert first (PHP 5 4)) 2 (↑a167903232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167903232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167903232 a167903234 (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r48)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167903232 a167903234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a167903232 a167903240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903240 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167903232 a167903264 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903264 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167903232 a167903360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903360 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167903232 a167903744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903744 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167903232 a167905280 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167905280 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a167903232 a167911424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167911424 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a167903232 a167936000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167936000 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a167903232 a167903232 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a168427520 ((2,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a167903232 a170000384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a170000384 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167903232 a176291840 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176291840 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167903232 a167903232 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a167903232 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a551542751360 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167903232 a140024881184 ((3,3),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a167903232 a8757837824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757837824 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167903232 a34527641600 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34527641600) (by decide +kernel) (transport p5_32401 p4_0123 a524810 a34527641600 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a167903232 a137606856704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606856704 a140024881184 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a167903232 a549923717120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923717120 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2181169152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false)}

def a2181169154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181169160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181169184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181169280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181169664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181171200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181177344 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181201920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181693440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,3),false)}

def a2183266304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,3),false)}

def a36540907520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,1),false)}

def a37145413640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a139620122624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,2),false)}

theorem r73 : RobS (insert first (PHP 5 4)) 2 (↑a2181169152 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2181169152 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181169152 a2181169154 (by decide +kernel) (cube_mono a2181169154 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r47)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181169152 a2181169154 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169154 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a2181169152 a2181169160 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169160 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181169152 a2181169184 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169184 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181169152 a2181169280 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169280 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181169152 a2181169664 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169664 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181169152 a2181171200 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181171200 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a2181169152 a2181177344 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181177344 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a2181169152 a2181201920 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181201920 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a2181693440 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181693440 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181169152 a2183266304 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183266304 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181169152 a2189557760 ((2,3),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a140024881184 ((3,1),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a2181169152 a37145413640 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145413640) (by decide +kernel) (transport p5_32014 p4_0231 a551911719530 a37145413640 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a10771103744 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771103744 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181169152 a36540907520 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36540907520) (by decide +kernel) (transport p5_32401 p4_0312 a2097674 a36540907520 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2181169152 a139620122624 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620122624 a140024881184 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a2181169152 a551936983040 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936983040 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34209792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false)}

def a34209794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false)}

def a34210304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,0),false)}

def a34211840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a34217984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,0),false)}

def a34242560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,0),false)}

def a571080704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,2),false)}

def a8624144384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624187650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a34393948160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,1),false)}

def a137473163264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a138019479584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a549790023680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,3),false)}

theorem r74 : RobS (insert first (PHP 5 4)) 2 (↑a34209792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34209792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34209792 a34209794 (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34209792 a34209794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a34209792 a34209800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209800 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34209792 a34209824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209824 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34209792 a34209920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209920 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34209792 a34210304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34210304 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34209792 a34211840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34211840 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a34209792 a34217984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34217984 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a34209792 a34242560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34242560 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a34209792 a34209792 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a34209792 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a551943831680 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34209792 a138019479584 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34209792 a34209792 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a168427520 ((3,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a34209792 a571080704 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a571080704) (by decide +kernel) (transport p5_23014 p4_0123 a8714 a571080704 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a34209792 a2181693440 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181693440 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34209792 a8624144384 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624144384 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34209792 a34393948160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393948160) (by decide +kernel) (transport p5_23401 p4_0123 a524810 a34393948160 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a34209792 a137473163264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473163264 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34209792 a549790023680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549790023680 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549764726784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,3),false)}

def a549764726786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764726792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764726816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764726912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764727296 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764728832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764734976 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764759552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((4,3),false)}

def a549798281216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((4,3),false)}

def a550301597696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a558354661376 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,0),false),((4,3),false)}

def a558390379010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a584124465152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a687203680256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,2),false),((4,3),false)}

def a687741739040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r75 : RobS (insert first (PHP 5 4)) 2 (↑a549764726784 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549764726784 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549764726784 a549764726786 (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r51))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549764726784 a549764726786 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549764726784 a549764726792 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726792 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a549764726784 a549764726816 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726816 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549764726784 a549764726912 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726912 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a549764726784 a549764727296 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764727296 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a549764726784 a549764728832 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764728832 a713644574728 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a549764726784 a549764734976 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764734976 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a549764726784 a549764759552 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764759552 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549764726784 a687741739040 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687741739040) (by decide +kernel) (transport p5_24013 p4_3012 a551911719530 a687741739040 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549764726784 a549764726784 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764726784 a558390379010 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a549764726784 a549764726784 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764726784 a549798281216 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549798281216 a558390379010 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41)))
  · exact Or.inl (branch_weaken a549764726784 a549898944512 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898944512 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a549764726784 a550301597696 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550301597696) (by decide +kernel) (transport p5_24301 p4_3120 a2097674 a550301597696 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549764726784 a551912210432 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551912210432 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549764726784 a558354661376 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354661376 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a549764726784 a584124465152 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584124465152) (by decide +kernel) (transport p5_24013 p4_1302 a2570 a584124465152 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a549764726784 a687203680256 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203680256 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a549764726784 a549764726784 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8590589952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false)}

def a8590589954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590589960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590589984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590590080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590590464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590592000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590598144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590622720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a9127460864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a10738073600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a42950328320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a146029543424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,2),false)}

def a146575859744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a558346403840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a560500211840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,0),false),((4,3),false)}

theorem r76 : RobS (insert first (PHP 5 4)) 2 (↑a8590589952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590589952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590589952 a8590589954 (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590589952 a8590589954 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a8590589952 a8590589960 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589960 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590589952 a8590589984 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589984 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590589952 a8590590080 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590080 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590589952 a8590590464 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590464 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590589952 a8590592000 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590592000 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a8590589952 a8590598144 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590598144 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a8590589952 a8590622720 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590622720 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a560500211840 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8590589952 a146575859744 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146575859744) (by decide +kernel) (transport p5_24013 p4_0132 a551911719530 a146575859744 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8590589952 a8624144384 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624144384 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590589952 a8724807680 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724807680 a713099446280 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024881184 a713099446280 (by decide +kernel) (by decide +kernel) r40)))
  · exact Or.inl (branch_weaken a8590589952 a9127460864 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9127460864) (by decide +kernel) (transport p5_24301 p4_0123 a2097674 a9127460864 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8590589952 a10738073600 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10738073600 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a42950328320 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42950328320) (by decide +kernel) (transport p5_24013 p4_0123 a2570 a42950328320 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a8590589952 a146029543424 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029543424 a146575859744 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146575859744) (by decide +kernel) (transport p5_24013 p4_0132 a551911719530 a146575859744 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590589952 a558346403840 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346403840 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2156003328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false)}

def a2156003330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156005376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156011520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156036096 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((3,3),false)}

def a2692874240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((3,3),false)}

def a10745937920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,0),false)}

def a36515741696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,1),false)}

def a139594956800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,2),false)}

def a457422569600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a551911817216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911844480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r77 : RobS (insert first (PHP 5 4)) 2 (↑a2156003328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2156003328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2156003328 a2156003330 (by decide +kernel) (cube_mono a2156003330 a551911850090 (by decide +kernel) r54))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2156003328 a2156003330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003330 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a2156003328 a2156003336 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003336 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a2156003328 a2156003360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003360 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a2156003328 a2156003456 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003456 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))
  · exact Or.inl (branch_weaken a2156003328 a2156003840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003840 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))
  · exact Or.inl (branch_weaken a2156003328 a2156005376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156005376 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))
  · exact Or.inl (branch_weaken a2156003328 a2156011520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156011520 a551911844480 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))
  · exact Or.inl (branch_weaken a2156003328 a2156036096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156036096 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a140133408800 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140133408800) (by decide +kernel) (transport p5_23014 p4_3012 a551911719530 a140133408800 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2156003328 a36652320776 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a2189557760 ((3,0),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2156003328 a2290221056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290221056 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2156003328 a2692874240 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2692874240) (by decide +kernel) (transport p5_23014 p4_3021 a8714 a2692874240 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a10745937920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745937920 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0213 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2156003328 a36515741696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36515741696) (by decide +kernel) (transport p5_23401 p4_3012 a2097674 a36515741696 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2156003328 a139594956800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594956800 a140133408800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140133408800) (by decide +kernel) (transport p5_23014 p4_3012 a551911719530 a140133408800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2156003328 a551911817216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911817216 a551911850090 (by decide +kernel) r54))

def a42074112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false)}

def a42074114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((3,0),false)}

def a42076160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((3,0),false)}

def a42082304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((3,0),false)}

def a42106880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((3,0),false)}

def a578945024 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,2),false)}

def a8632008704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a8632051970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a34401812480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,1),false)}

def a137481027584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a549797888000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,3),false)}

theorem r78 : RobS (insert first (PHP 5 4)) 2 (↑a42074112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42074112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42074112 a42074114 (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42074112 a42074114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  · exact Or.inl (branch_weaken a42074112 a42074120 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074120 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a42074112 a42074144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074144 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a42074112 a42074240 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074240 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a42074112 a42074624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074624 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a42074112 a42076160 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42076160 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  · exact Or.inl (branch_weaken a42074112 a42082304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42082304 a8632051970 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  · exact Or.inl (branch_weaken a42074112 a42106880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42106880 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  · exact Or.inl (branch_weaken a42074112 a42074112 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a138019479584 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42074112 a34538391560 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42074112 a42074112 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a42074112 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a176291840 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176291840 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42074112 a578945024 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a578945024) (by decide +kernel) (transport p5_32014 p4_0231 a8714 a578945024 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a42074112 a2189557760 ((3,3),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a42074112 a8632008704 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8632008704 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a42074112 a34401812480 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34401812480) (by decide +kernel) (transport p5_23401 p4_0312 a2097674 a34401812480 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a42074112 a137481027584 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481027584 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42074112 a549797888000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797888000 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137581559808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,2),false)}

def a137581559816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581560320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581561856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581568000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581592576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581690880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137583656960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137615114240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138118430720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a146171494400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a171941298176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a687337373696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,2),false),((4,3),false)}

def a688981573760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

theorem r79 : RobS (insert first (PHP 5 4)) 2 (↑a137581559808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137581559808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137581559808 a137581559810 (by decide +kernel) r17)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137581559808 a137581559810 ((0,0),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a137581559808 a137581559816 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559816 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a137581559808 a137581559840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559840 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137581559808 a137581559936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559936 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581560320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137581559810 a137581560320 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a137581559808 a137581561856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581561856 a713644574728 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a137581559808 a137581568000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581568000 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137581559808 a137581592576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581592576 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34102 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581690880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581690880 a138120142880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23014 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137582084096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137582084096 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a137581559808 a137583656960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137583656960 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a137615114240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137615114240 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a138118430720 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138118430720) (by decide +kernel) (transport p5_34201 p4_2130 a2097674 a138118430720 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137581559808 a139729043456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139729043456 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137581559808 a146171494400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146171494400 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a137581559808 a171941298176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171941298176) (by decide +kernel) (transport p5_43201 p4_1230 a2097674 a171941298176 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a687337373696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687337373696 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))

#print axioms r79

end RUPResearch.KernelDominance8
