import KernelDominance7Node9

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a9160359936 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false)}

def a9160359938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160359944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160359968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160360064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160360448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160361984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160368128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160392704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160491008 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160534274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160884224 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9162457088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a9168748544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a43520098304 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false),((4,1),false)}

theorem r160 : RobS (insert first (PHP 5 4)) 2 (↑a9160359936 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9160359936 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9160359936 a9160359938 (by decide +kernel) (cube_mono a9160359938 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9160359936 a9160359938 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359938 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a9160359936 a9160359944 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359944 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9160359936 a9160359968 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359968 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9160359936 a9160360064 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160360064 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9160359936 a9160360448 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160360448 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9160359936 a9160361984 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160361984 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a9160359936 a9160368128 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160368128 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a9160359936 a9160392704 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160392704 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a9160359936 a9160491008 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160491008 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9160359936 a9160884224 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160884224 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9160359936 a9162457088 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9162457088 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9160359936 a9168748544 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9168748544 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9160359936 a9160359936 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160359936 a560132554880 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a9160359936 a9160359936 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160359936 a45735217160 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a9160359936 a9160359936 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160359936 a43520098304 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43520098304) (by decide +kernel) (transport p5_43012 p4_0123 a8714 a43520098304 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a9160359936 a146599313408 ((4,2),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a9160359936 a558916173824 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558916173824 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a36641964032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641966246 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36642006536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a139721179136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a140025274400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r161 : RobS (insert first (PHP 5 4)) 2 (↑a2282225664 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a2282225664 a2290614272 ((2,3),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2282225664 a140025274400 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2282225664 a2282225664 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2282225664 a11425939970 ((3,2),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a2282225664 a2282225664 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2282225664 a10872160256 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10872160256 a11425939970 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a2282225664 a36641964032 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641964032) (by decide +kernel) (transport p5_32401 p4_1302 a131594 a36641964032 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2282225664 a139721179136 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139721179136 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a552038039552 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552038039552 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a671612928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false)}

def a671612930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,2),false)}

def a671612936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false),((3,2),false)}

def a671612960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((3,2),false)}

def a671613056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((3,2),false)}

def a671613440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,1),false),((3,2),false)}

def a671614976 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,1),false),((3,2),false)}

def a671621120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,1),false),((3,2),false)}

def a671645696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,1),false),((3,2),false)}

def a671744000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((3,2),false)}

def a680001536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261547520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,0),false)}

def a35031351296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35031353510 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35031393800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a550427426816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,3),false)}

def a551543144576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r162 : RobS (insert first (PHP 5 4)) 2 (↑a671612928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a671612928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671612928 a671612930 (by decide +kernel) (cube_mono a671612930 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671612928 a671612930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612930 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671612928 a671612936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612936 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671612928 a671612960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612960 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671612928 a671613056 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671613056 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671612928 a671613440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671613440 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671612928 a671614976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671614976 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671612928 a671621120 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671621120 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671612928 a671645696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671645696 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671612928 a671744000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671744000 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a671612928 a671612928 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671612928 a673710080 ((2,2),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a671612928 a680001536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a680001536 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a671612928 a551543144576 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a671612928 a671612928 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671612928 a671612928 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671612928 a11425939970 ((3,3),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a671612928 a9261547520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261547520 a11425939970 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a671612928 a35031351296 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031351296) (by decide +kernel) (transport p5_32401 p4_1203 a131594 a35031351296 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a671612928 a138110566400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110566400 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a671612928 a550427426816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550427426816 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

theorem r163 : RobS (insert first (PHP 5 4)) 2 (↑a168296448 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a168296448 a168427520 ((2,0),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a168296448 a168296448 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a170393600 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a170393600 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a168296448 a176685056 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176685056 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a168296448 a168296448 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a168296448 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a551543144576 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a168296448 a140025274400 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a168296448 a8758231040 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8758231040 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a168296448 a34528034816 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528034816) (by decide +kernel) (transport p5_32401 p4_1023 a131594 a34528034816 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a168296448 a137607249920 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137607249920 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a549924110336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549924110336 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a36649828352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652320776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139729043456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a140033138720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r164 : RobS (insert first (PHP 5 4)) 2 (↑a2290089984 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2290089984 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2290089984 a2290089986 (by decide +kernel) (cube_mono a2290089986 a45793542658 (by decide +kernel) r86))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2290089984 a2290089986 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089986 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a2290089984 a2290089992 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089992 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a2290089984 a2290090016 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090016 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a2290089984 a2290090112 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090112 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a2290089984 a2290090496 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090496 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a2290089984 a2290092032 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290092032 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a2290089984 a2290098176 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290098176 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a2290089984 a2290122752 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290122752 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a2290089984 a2290221056 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290221056 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a2290089984 a2290614272 ((2,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2290089984 a2292187136 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2292187136 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a140033138720 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a45793542658 ((3,2),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a10880024576 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10880024576 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a2290089984 a36649828352 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36649828352) (by decide +kernel) (transport p5_34201 p4_1302 a524810 a36649828352 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2290089984 a139729043456 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139729043456 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2290089984 a552045903872 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552045903872 a552045936746 (by decide +kernel) r94))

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

theorem r165 : RobS (insert first (PHP 5 4)) 2 (↑a2189426688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2189426688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2189426688 a2189426690 (by decide +kernel) (cube_mono a2189426690 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2189426688 a2189426690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426690 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2189426688 a2189426696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426696 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2189426688 a2189426720 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426720 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2189426688 a2189426816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426816 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a2189426688 a2189427200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189427200 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a2189426688 a2189428736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189428736 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a2189426688 a2189434880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189434880 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a2189426688 a2189459456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189459456 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2189426688 a2189557760 ((2,0),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a2189426688 a2189950976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189950976 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2189426688 a2191523840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2191523840 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a140033138720 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2189426688 a37153671176 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37153671176) (by decide +kernel) (transport p5_32014 p4_3021 a551911719530 a37153671176 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a10779361280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10779361280 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2189426688 a36549165056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36549165056) (by decide +kernel) (transport p5_32401 p4_3012 a2097674 a36549165056 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2189426688 a139628380160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139628380160 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2189426688 a551945240576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551945240576 a551945273450 (by decide +kernel) r95))

def a143130624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false)}

def a143130626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,1),false)}

def a143131136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((3,1),false)}

def a143132672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((3,1),false)}

def a143138816 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((3,1),false)}

def a143163392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((3,1),false)}

def a8733065216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a34502868992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a34502871206 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a34502911496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a137582084096 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a549898944512 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,3),false)}

theorem r166 : RobS (insert first (PHP 5 4)) 2 (↑a143130624 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a143130624 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a143130624 a143130626 (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a143130624 a143130626 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143130632 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130632 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143130656 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130656 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143130752 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130752 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143131136 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a143131136 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143132672 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143132672 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143138816 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a143138816 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a143163392 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a143163392 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a143130624 a138120142880 ((2,0),false) (by decide +kernel) (by decide +kernel) r79)
  · exact Or.inl (branch_weaken a143130624 a143130624 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a8768782850 ((2,2),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a143130624 a143130624 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a176685056 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176685056 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a143130624 a143130624 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a680001536 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a680001536 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a143130624 a2290614272 ((3,3),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a143130624 a8733065216 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8733065216 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a143130624 a34502868992 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502868992) (by decide +kernel) (transport p5_23401 p4_1302 a131594 a34502868992 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a143130624 a137582084096 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137582084096 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a143130624 a549898944512 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898944512 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2156396544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false)}

def a2156396546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156397056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156398592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156404736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156429312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((3,3),false)}

def a10746331136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,0),false)}

def a36516134912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,1),false)}

def a37053005824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a139595350016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a551912210432 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912237696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r167 : RobS (insert first (PHP 5 4)) 2 (↑a2156396544 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2156396544 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2156396544 a2156396546 (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2156396544 a2156396546 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2156396544 a2156396552 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396552 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2156396544 a2156396576 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396576 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2156396544 a2156396672 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396672 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a2156396544 a2156397056 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156397056 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a2156396544 a2156398592 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156398592 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a2156396544 a2156404736 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156404736 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2156396544 a2156429312 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156429312 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2156396544 a174493147168 ((2,0),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a10782048770 ((2,2),false) (by decide +kernel) (by decide +kernel) r83)
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a2189950976 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189950976 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2156396544 a2290614272 ((3,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2156396544 a37053005824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37053005824 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a10746331136 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10746331136 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2156396544 a36516134912 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36516134912) (by decide +kernel) (transport p5_24301 p4_1302 a524810 a36516134912 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2156396544 a139595350016 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139595350016 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2156396544 a551912210432 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551912210432 a551912243306 (by decide +kernel) r124))

def a136839168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false)}

def a136839170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((3,1),false)}

def a136841216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((3,1),false)}

def a136847360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a136871936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((3,1),false)}

def a8726773760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a34496577536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a34496579750 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a34496620040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a137575792640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,2),false)}

def a549892653056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,3),false)}

theorem r168 : RobS (insert first (PHP 5 4)) 2 (↑a136839168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a136839168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136839168 a136839170 (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136839168 a136839170 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839176 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839176 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839200 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839296 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839680 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136841216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136841216 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136847360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136847360 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136871936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136871936 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a552044494976 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a136839168 a136839168 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a136839168 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a8768782850 ((2,3),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a136839168 a170393600 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a170393600 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a136839168 a136839168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a673710080 ((3,2),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a136839168 a2284322816 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2284322816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a8726773760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726773760 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a136839168 a34496577536 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496577536) (by decide +kernel) (transport p5_23401 p4_1203 a131594 a34496577536 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a136839168 a137575792640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575792640 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a549892653056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892653056 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134873088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false)}

def a134873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,1),false)}

def a134875136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a134881280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,1),false)}

def a134905856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,1),false)}

def a8724807680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,0),false)}

def a34494611456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494613670 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494653960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a137573826560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a549890686976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,3),false)}

theorem r169 : RobS (insert first (PHP 5 4)) 2 (↑a134873088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134873088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134873088 a134873090 (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134873088 a134873090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873096 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873120 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873216 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873600 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134875136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134875136 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134881280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134881280 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134905856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134905856 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873088 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a134873088 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a552044494976 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134873088 a138120142880 ((2,3),false) (by decide +kernel) (by decide +kernel) r79)
  · exact Or.inl (branch_weaken a134873088 a168427520 ((3,0),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a134873088 a134873088 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a671744000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671744000 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a134873088 a2282356736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282356736 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a8724807680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724807680 a713099446280 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a134873088 a34494611456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494611456) (by decide +kernel) (transport p5_23401 p4_1023 a131594 a34494611456 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134873088 a137573826560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573826560 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a134873088 a549890686976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890686976 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a673185792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false)}

def a673185794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,2),false)}

def a673185800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673185824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,1),false),((3,2),false)}

def a673185920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((3,2),false)}

def a673186304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,1),false),((3,2),false)}

def a673187840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673193984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,1),false),((3,2),false)}

def a673218560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,1),false),((3,2),false)}

def a673316864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((3,2),false)}

def a681574400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((3,2),false)}

def a9263120384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,0),false)}

def a35032924160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041708040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a550428999680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,3),false)}

def a551544717440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r170 : RobS (insert first (PHP 5 4)) 2 (↑a673185792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a673185792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a673185792 a673185794 (by decide +kernel) (cube_mono a673185794 a138112147610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a673185792 a673185794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185794 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a673185792 a673185800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185800 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a673185792 a673185824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185824 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a673185792 a673185920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185920 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a673185792 a673186304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a673186304 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a673185792 a673187840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a673187840 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a673185792 a673193984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673193984 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a673185792 a673218560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a673218560 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a673185792 a673316864 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a673316864 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a673185792 a673710080 ((2,1),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a673185792 a673185792 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673185792 a681574400 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a681574400 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a673185792 a551544717440 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a673185792 a673185792 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673185792 a673185792 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673185792 a11427512834 ((3,3),false) (by decide +kernel) (by decide +kernel) r81)
  · exact Or.inl (branch_weaken a673185792 a9263120384 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9263120384 a11427512834 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a673185792 a35032924160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35032924160) (by decide +kernel) (transport p5_34201 p4_1203 a524810 a35032924160 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a673185792 a138112139264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138112139264 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a673185792 a550428999680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550428999680 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2686451712 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false)}

def a2686451714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686451720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686451744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686451840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686452224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686453760 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686459904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686484480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686582784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686976000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a11276386304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,0),false)}

def a37046190080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,1),false)}

def a37147379720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

theorem r171 : RobS (insert first (PHP 5 4)) 2 (↑a2686451712 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2686451712 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2686451712 a2686451714 (by decide +kernel) (cube_mono a2686451714 a140125413530 (by decide +kernel) r108))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2686451712 a2686451714 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451714 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2686451712 a2686451720 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451720 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2686451712 a2686451744 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451744 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a2686451712 a2686451840 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451840 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2686451712 a2686452224 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686452224 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a2686451712 a2686453760 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686453760 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a2686451712 a2686459904 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686459904 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2686451712 a2686484480 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686484480 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a2686451712 a2686582784 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686582784 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2686451712 a2686976000 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686976000 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2686451712 a2686451712 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2686451712 a37054578688 ((2,3),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a2686451712 a37147379720 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37147379720) (by decide +kernel) (transport p5_32014 p4_2031 a551911719530 a37147379720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2686451712 a11427512834 ((3,1),false) (by decide +kernel) (by decide +kernel) r81)
  · exact Or.inl (branch_weaken a2686451712 a2686451712 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2686451712 a2686451712 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2686451712 a11276386304 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a11276386304 a11427512834 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a2686451712 a37046190080 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37046190080) (by decide +kernel) (transport p5_32401 p4_2310 a2097674 a37046190080 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2686451712 a140125405184 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140125405184 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2686451712 a552442265600 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552442265600 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a140024881184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a549923717120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,3),false)}

def a551542751360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r172 : RobS (insert first (PHP 5 4)) 2 (↑a167903232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167903232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167903232 a167903234 (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167903232 a167903234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a167903232 a167903240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903240 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167903232 a167903264 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903264 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167903232 a167903360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903360 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167903232 a167903744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903744 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167903232 a167905280 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167905280 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a167903232 a167911424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167911424 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a167903232 a167936000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167936000 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a167903232 a167903232 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a168427520 ((2,1),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a167903232 a170000384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a170000384 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167903232 a176291840 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176291840 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167903232 a167903232 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a167903232 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a551542751360 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167903232 a140024881184 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167903232 a8757837824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757837824 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167903232 a34527641600 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34527641600) (by decide +kernel) (transport p5_32401 p4_0123 a524810 a34527641600 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a167903232 a137606856704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606856704 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167903232 a549923717120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923717120 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

theorem r173 : RobS (insert first (PHP 5 4)) 2 (↑a2181169152 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2181169152 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181169152 a2181169154 (by decide +kernel) (cube_mono a2181169154 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181169152 a2181169154 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169154 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2181169152 a2181169160 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169160 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181169152 a2181169184 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169184 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181169152 a2181169280 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169280 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181169152 a2181169664 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169664 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181169152 a2181171200 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181171200 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2181169152 a2181177344 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181177344 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2181169152 a2181201920 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181201920 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a2181693440 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181693440 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181169152 a2183266304 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183266304 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181169152 a2189557760 ((2,3),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a140024881184 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181169152 a37145413640 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145413640) (by decide +kernel) (transport p5_32014 p4_0231 a551911719530 a37145413640 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a10771103744 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771103744 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181169152 a36540907520 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36540907520) (by decide +kernel) (transport p5_32401 p4_0312 a2097674 a36540907520 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2181169152 a139620122624 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620122624 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181169152 a551936983040 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936983040 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a572522496 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false)}

def a572522498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572522504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,2),false)}

def a572522528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,0),false),((3,2),false)}

def a572522624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,2),false)}

def a572523008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572524544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,0),false),((3,2),false)}

def a572530688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,0),false),((3,2),false)}

def a572555264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,0),false),((3,2),false)}

def a573046784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((3,2),false)}

def a580911104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((3,2),false)}

def a34932260864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,1),false)}

def a550328336384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,3),false)}

theorem r174 : RobS (insert first (PHP 5 4)) 2 (↑a572522496 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a572522496 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a572522496 a572522498 (by decide +kernel) (cube_mono a572522498 a138011484314 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a572522496 a572522498 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522498 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a572522496 a572522504 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522504 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a572522496 a572522528 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522528 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a572522496 a572522624 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522624 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a572522496 a572523008 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a572523008 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a572522496 a572524544 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a572524544 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a572522496 a572530688 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572530688 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a572522496 a572555264 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a572555264 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a572522496 a572653568 ((2,0),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a572522496 a573046784 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a573046784 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a572522496 a572522496 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572522496 a580911104 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a580911104 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a572522496 a572522496 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572522496 a551544717440 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a572522496 a572522496 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572522496 a37147379720 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37147379720) (by decide +kernel) (transport p5_32014 p4_2031 a551911719530 a37147379720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a572522496 a9162457088 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9162457088 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a572522496 a34932260864 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34932260864) (by decide +kernel) (transport p5_32401 p4_2013 a2097674 a34932260864 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a572522496 a138011475968 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138011475968 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a572522496 a550328336384 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550328336384 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a570556416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false)}

def a570556418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false),((3,2),false)}

def a570556424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,2),false)}

def a570556448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,2),false)}

def a570556544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,2),false)}

def a570556928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false),((3,2),false)}

def a570558464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false),((3,2),false)}

def a570564608 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false),((3,2),false)}

def a570589184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false),((3,2),false)}

def a571080704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,2),false)}

def a578945024 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,2),false)}

def a34930294784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,1),false)}

def a550326370304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,3),false)}

theorem r175 : RobS (insert first (PHP 5 4)) 2 (↑a570556416 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a570556416 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570556416 a570556418 (by decide +kernel) (cube_mono a570556418 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570556416 a570556418 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556418 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a570556416 a570556424 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556424 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570556416 a570556448 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556448 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570556416 a570556544 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556544 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570556416 a570556928 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556928 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570556416 a570558464 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570558464 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a570556416 a570564608 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570564608 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a570556416 a570589184 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570589184 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a570556416 a570556416 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570556416 a571080704 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a571080704 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a570556416 a572653568 ((2,2),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a570556416 a578945024 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a578945024 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a570556416 a570556416 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570556416 a551542751360 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570556416 a570556416 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570556416 a37145413640 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145413640) (by decide +kernel) (transport p5_32014 p4_0231 a551911719530 a37145413640 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570556416 a9160491008 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160491008 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570556416 a34930294784 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34930294784) (by decide +kernel) (transport p5_32401 p4_0213 a2097674 a34930294784 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a570556416 a138009509888 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009509888 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a570556416 a550326370304 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326370304 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r175

end RUPResearch.KernelDominance7
