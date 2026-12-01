import KernelDominance6Node35

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137438953504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,2),false)}

def a137438954016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,2),false)}

def a137438955552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,2),false)}

def a137438961696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,2),false)}

def a137438986272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,2),false)}

theorem r576 : RobS (insert first (PHP 5 4)) 3 (↑a137438953504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953504 a137438953506 (by decide +kernel) r319)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953504 a137438953506 ((0,0),false) (by decide +kernel) (by decide +kernel) r319)
  · exact Or.inl (branch_weaken a137438953504 a137438953512 ((0,1),false) (by decide +kernel) (by decide +kernel) r318)
  · exact Or.inl (branch_weaken a137438953504 a137438953504 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953504 a137438953632 ((0,3),false) (by decide +kernel) (by decide +kernel) r315)
  · exact Or.inl (branch_weaken a137438953504 a137438954016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954016 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137438953504 a137438955552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955552 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137438953504 a137438961696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961696 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137438953504 a137438986272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986272 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137438953504 a137439084576 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084576 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137438953504 a137439477792 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477792 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137438953504 a137441050656 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050656 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137438953504 a137447342112 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342112 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137438953504 a137472507936 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507936 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953504 a137573171232 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953504 a137975824416 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824416 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137438953504 a139586437152 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437152 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953504 a146028888096 ((4,0),false) (by decide +kernel) (by decide +kernel) r313)
  · exact Or.inl (branch_weaken a137438953504 a171798691872 ((4,1),false) (by decide +kernel) (by decide +kernel) r312)
  · exact Or.inl (branch_weaken a137438953504 a137438953504 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953504 a687194767392 ((4,3),false) (by decide +kernel) (by decide +kernel) r311)

def a34359738400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,1),false)}

def a34359738402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,1),false)}

def a34359738912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,1),false)}

def a34359740448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,1),false)}

def a34359746592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,1),false)}

theorem r577 : RobS (insert first (PHP 5 4)) 3 (↑a34359738400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34359738400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738400 a34359738402 (by decide +kernel) (cube_mono a34359738402 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738400 a34359738402 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738402 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738400 a34359738408 ((0,1),false) (by decide +kernel) (by decide +kernel) r328)
  · exact Or.inl (branch_weaken a34359738400 a34359738400 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738400 a34359738528 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738528 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738400 a34359738912 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359746562 a34359738912 (by decide +kernel) (by decide +kernel) r464))
  · exact Or.inl (branch_weaken a34359738400 a34359740448 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740448 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738400 a34359746592 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746592 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738400 a34359771168 ((1,3),false) (by decide +kernel) (by decide +kernel) r443)
  · exact Or.inl (branch_weaken a34359738400 a34359869472 ((2,0),false) (by decide +kernel) (by decide +kernel) r388)
  · exact Or.inl (branch_weaken a34359738400 a34360262688 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262688 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738400 a34361835552 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835552 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738400 a34368127008 ((2,3),false) (by decide +kernel) (by decide +kernel) r374)
  · exact Or.inl (branch_weaken a34359738400 a34393292832 ((3,0),false) (by decide +kernel) (by decide +kernel) r353)
  · exact Or.inl (branch_weaken a34359738400 a34493956128 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956128 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738400 a34896609312 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609312 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738400 a36507222048 ((3,3),false) (by decide +kernel) (by decide +kernel) r332)
  · exact Or.inl (branch_weaken a34359738400 a42949672992 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949672992 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738400 a34359738400 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738400 a171798691872 ((4,2),false) (by decide +kernel) (by decide +kernel) r312)
  · exact Or.inl (branch_weaken a34359738400 a584115552288 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552288 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8589934624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false)}

def a8589934632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,0),false)}

def a8589935136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,0),false)}

def a8589936672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,0),false)}

def a8589942816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,0),false)}

theorem r578 : RobS (insert first (PHP 5 4)) 3 (↑a8589934624 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934624 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934624 a8589934626 (by decide +kernel) r329)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934624 a8589934626 ((0,0),false) (by decide +kernel) (by decide +kernel) r329)
  · exact Or.inl (branch_weaken a8589934624 a8589934632 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934624 a8589934624 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934624 a8589934752 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934752 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934624 a8589935136 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935136 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934624 a8589936672 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589942792 a8589936672 (by decide +kernel) (by decide +kernel) r463))
  · exact Or.inl (branch_weaken a8589934624 a8589942816 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942816 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934624 a8589967392 ((1,3),false) (by decide +kernel) (by decide +kernel) r444)
  · exact Or.inl (branch_weaken a8589934624 a8590065696 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065696 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934624 a8590458912 ((2,1),false) (by decide +kernel) (by decide +kernel) r387)
  · exact Or.inl (branch_weaken a8589934624 a8592031776 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031776 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934624 a8598323232 ((2,3),false) (by decide +kernel) (by decide +kernel) r375)
  · exact Or.inl (branch_weaken a8589934624 a8623489056 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489056 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934624 a8724152352 ((3,1),false) (by decide +kernel) (by decide +kernel) r352)
  · exact Or.inl (branch_weaken a8589934624 a9126805536 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805536 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934624 a10737418272 ((3,3),false) (by decide +kernel) (by decide +kernel) r333)
  · exact Or.inl (branch_weaken a8589934624 a8589934624 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934624 a42949672992 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949672992 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934624 a146028888096 ((4,2),false) (by decide +kernel) (by decide +kernel) r313)
  · exact Or.inl (branch_weaken a8589934624 a558345748512 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748512 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false)}

def a672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false)}

def a2208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false)}

def a131232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false)}

def a524448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false)}

theorem r579 : RobS (insert first (PHP 5 4)) 3 (↑a160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a160 a34494482598 (by decide +kernel) r497)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a160 a34494482598 ((0,0),false) (by decide +kernel) (by decide +kernel) r497)
  · exact Or.inl (branch_weaken a160 a8623620777 ((0,1),false) (by decide +kernel) (by decide +kernel) r498)
  · exact Or.inl (branch_weaken a160 a160 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a160 a160 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a160 a672 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a672 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a160 a2208 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2208 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a160 a8352 ((1,2),false) (by decide +kernel) (by decide +kernel) r458)
  · exact Or.inl (branch_weaken a160 a32928 ((1,3),false) (by decide +kernel) (by decide +kernel) r445)
  · exact Or.inl (branch_weaken a160 a131232 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131232 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a160 a524448 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524448 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a160 a2097312 ((2,2),false) (by decide +kernel) (by decide +kernel) r434)
  · exact Or.inl (branch_weaken a160 a8388768 ((2,3),false) (by decide +kernel) (by decide +kernel) r431)
  · exact Or.inl (branch_weaken a160 a33554592 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554592 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a160 a134217888 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217888 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a160 a536871072 ((3,2),false) (by decide +kernel) (by decide +kernel) r362)
  · exact Or.inl (branch_weaken a160 a2147483808 ((3,3),false) (by decide +kernel) (by decide +kernel) r334)
  · exact Or.inl (branch_weaken a160 a8589934752 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934752 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a160 a34359738528 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738528 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a160 a137438953632 ((4,2),false) (by decide +kernel) (by decide +kernel) r315)
  · exact Or.inl (branch_weaken a160 a549755814048 ((4,3),false) (by decide +kernel) (by decide +kernel) r314)

def a136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false)}

def a648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false)}

def a8328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false)}

def a131208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false)}

def a2097288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false)}

theorem r580 : RobS (insert first (PHP 5 4)) 3 (↑a136 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a136 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136 a137977929882 (by decide +kernel) r496)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136 a137977929882 ((0,0),false) (by decide +kernel) (by decide +kernel) r496)
  · exact Or.inl (branch_weaken a136 a136 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136 a8623620777 ((0,2),false) (by decide +kernel) (by decide +kernel) r498)
  · exact Or.inl (branch_weaken a136 a136 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136 a648 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a648 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a136 a2184 ((1,1),false) (by decide +kernel) (by decide +kernel) r465)
  · exact Or.inl (branch_weaken a136 a8328 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a136 a32904 ((1,3),false) (by decide +kernel) (by decide +kernel) r446)
  · exact Or.inl (branch_weaken a136 a131208 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a136 a524424 ((2,1),false) (by decide +kernel) (by decide +kernel) r437)
  · exact Or.inl (branch_weaken a136 a2097288 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a136 a8388744 ((2,3),false) (by decide +kernel) (by decide +kernel) r432)
  · exact Or.inl (branch_weaken a136 a33554568 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a136 a134217864 ((3,1),false) (by decide +kernel) (by decide +kernel) r363)
  · exact Or.inl (branch_weaken a136 a536871048 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871048 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a136 a2147483784 ((3,3),false) (by decide +kernel) (by decide +kernel) r335)
  · exact Or.inl (branch_weaken a136 a8589934728 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a136 a34359738504 ((4,1),false) (by decide +kernel) (by decide +kernel) r326)
  · exact Or.inl (branch_weaken a136 a137438953608 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a136 a549755814024 ((4,3),false) (by decide +kernel) (by decide +kernel) r316)

def a40 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false)}

def a552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false)}

def a32808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false)}

def a131112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false)}

def a8388648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false)}

def a33554472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false)}

def a2147483688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false)}

theorem r581 : RobS (insert first (PHP 5 4)) 3 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a40 a551911719018 (by decide +kernel) r485)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a40 a551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) r485)
  · exact Or.inl (branch_weaken a40 a40 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a40 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) r498)
  · exact Or.inl (branch_weaken a40 a552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a40 a2088 ((1,1),false) (by decide +kernel) (by decide +kernel) r466)
  · exact Or.inl (branch_weaken a40 a8232 ((1,2),false) (by decide +kernel) (by decide +kernel) r459)
  · exact Or.inl (branch_weaken a40 a32808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a40 a131112 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a40 a524328 ((2,1),false) (by decide +kernel) (by decide +kernel) r438)
  · exact Or.inl (branch_weaken a40 a2097192 ((2,2),false) (by decide +kernel) (by decide +kernel) r435)
  · exact Or.inl (branch_weaken a40 a8388648 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a40 a33554472 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a40 a134217768 ((3,1),false) (by decide +kernel) (by decide +kernel) r367)
  · exact Or.inl (branch_weaken a40 a536870952 ((3,2),false) (by decide +kernel) (by decide +kernel) r365)
  · exact Or.inl (branch_weaken a40 a2147483688 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a40 a8589934632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a40 a34359738408 ((4,1),false) (by decide +kernel) (by decide +kernel) r328)
  · exact Or.inl (branch_weaken a40 a137438953512 ((4,2),false) (by decide +kernel) (by decide +kernel) r318)
  · exact Or.inl (branch_weaken a40 a549755813928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r485))

def a130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false)}

def a2178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false)}

def a8322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false)}

def a524418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false)}

def a2097282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false)}

theorem r582 : RobS (insert first (PHP 5 4)) 3 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a130 a137977929882 (by decide +kernel) r496)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a130 a130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a137977929882 ((0,1),false) (by decide +kernel) (by decide +kernel) r496)
  · exact Or.inl (branch_weaken a130 a34494482598 ((0,2),false) (by decide +kernel) (by decide +kernel) r497)
  · exact Or.inl (branch_weaken a130 a130 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a642 ((1,0),false) (by decide +kernel) (by decide +kernel) r468)
  · exact Or.inl (branch_weaken a130 a2178 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a130 a8322 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8322 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a130 a32898 ((1,3),false) (by decide +kernel) (by decide +kernel) r447)
  · exact Or.inl (branch_weaken a130 a131202 ((2,0),false) (by decide +kernel) (by decide +kernel) r440)
  · exact Or.inl (branch_weaken a130 a524418 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a130 a2097282 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a130 a8388738 ((2,3),false) (by decide +kernel) (by decide +kernel) r433)
  · exact Or.inl (branch_weaken a130 a33554562 ((3,0),false) (by decide +kernel) (by decide +kernel) r364)
  · exact Or.inl (branch_weaken a130 a134217858 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a130 a536871042 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a130 a2147483778 ((3,3),false) (by decide +kernel) (by decide +kernel) r336)
  · exact Or.inl (branch_weaken a130 a8589934722 ((4,0),false) (by decide +kernel) (by decide +kernel) r327)
  · exact Or.inl (branch_weaken a130 a34359738498 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738498 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a130 a137438953602 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a130 a549755814018 ((4,3),false) (by decide +kernel) (by decide +kernel) r317)

def a34 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false)}

def a2082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false)}

def a32802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false)}

def a524322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false)}

def a8388642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false)}

def a134217762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false)}

def a2147483682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false)}

theorem r583 : RobS (insert first (PHP 5 4)) 3 (↑a34 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34 a551911719018 (by decide +kernel) r485)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34 a34 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34 a551911719018 ((0,1),false) (by decide +kernel) (by decide +kernel) r485)
  · exact Or.inl (branch_weaken a34 a34 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34 a34494482598 ((0,3),false) (by decide +kernel) (by decide +kernel) r497)
  · exact Or.inl (branch_weaken a34 a546 ((1,0),false) (by decide +kernel) (by decide +kernel) r469)
  · exact Or.inl (branch_weaken a34 a2082 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2082 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34 a8226 ((1,2),false) (by decide +kernel) (by decide +kernel) r460)
  · exact Or.inl (branch_weaken a34 a32802 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a34 a131106 ((2,0),false) (by decide +kernel) (by decide +kernel) r441)
  · exact Or.inl (branch_weaken a34 a524322 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34 a2097186 ((2,2),false) (by decide +kernel) (by decide +kernel) r436)
  · exact Or.inl (branch_weaken a34 a8388642 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a34 a33554466 ((3,0),false) (by decide +kernel) (by decide +kernel) r369)
  · exact Or.inl (branch_weaken a34 a134217762 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34 a536870946 ((3,2),false) (by decide +kernel) (by decide +kernel) r366)
  · exact Or.inl (branch_weaken a34 a2147483682 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a34 a8589934626 ((4,0),false) (by decide +kernel) (by decide +kernel) r329)
  · exact Or.inl (branch_weaken a34 a34359738402 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738402 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34 a137438953506 ((4,2),false) (by decide +kernel) (by decide +kernel) r319)
  · exact Or.inl (branch_weaken a34 a549755813922 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r485))

def a10 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false)}

def a8202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false)}

def a32778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false)}

def a2097162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false)}

def a8388618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false)}

def a536870922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false)}

def a2147483658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false)}

def a137438953482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,2),false)}

def a549755813898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,3),false)}

theorem r584 : RobS (insert first (PHP 5 4)) 3 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10 a551911719018 (by decide +kernel) r485)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10 a10 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a10 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) r485)
  · exact Or.inl (branch_weaken a10 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) r496)
  · exact Or.inl (branch_weaken a10 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) r470)
  · exact Or.inl (branch_weaken a10 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) r467)
  · exact Or.inl (branch_weaken a10 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a10 a32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a10 a131082 ((2,0),false) (by decide +kernel) (by decide +kernel) r442)
  · exact Or.inl (branch_weaken a10 a524298 ((2,1),false) (by decide +kernel) (by decide +kernel) r439)
  · exact Or.inl (branch_weaken a10 a2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a10 a8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a10 a33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) r370)
  · exact Or.inl (branch_weaken a10 a134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) r368)
  · exact Or.inl (branch_weaken a10 a536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a10 a2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a10 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) r331)
  · exact Or.inl (branch_weaken a10 a34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) r330)
  · exact Or.inl (branch_weaken a10 a137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a10 a549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r485))

def a549755813896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,3),false)}

def a549755814408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,3),false)}

def a549755815944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,3),false)}

def a549755846664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,3),false)}

theorem r585 : RobS (insert first (PHP 5 4)) 3 (↑a549755813896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813896 a549755813898 (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813896 a549755813898 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813896 a549755813896 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813896 a549755813928 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813896 a549755814024 ((0,3),false) (by decide +kernel) (by decide +kernel) r316)
  · exact Or.inl (branch_weaken a549755813896 a549755814408 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755815938 a549755814408 (by decide +kernel) (by decide +kernel) r471))
  · exact Or.inl (branch_weaken a549755813896 a549755815944 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a549755822088 ((1,2),false) (by decide +kernel) (by decide +kernel) r461)
  · exact Or.inl (branch_weaken a549755813896 a549755846664 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846664 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813896 a549755944968 ((2,0),false) (by decide +kernel) (by decide +kernel) r416)
  · exact Or.inl (branch_weaken a549755813896 a549756338184 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a549757911048 ((2,2),false) (by decide +kernel) (by decide +kernel) r411)
  · exact Or.inl (branch_weaken a549755813896 a549764202504 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813896 a549789368328 ((3,0),false) (by decide +kernel) (by decide +kernel) r350)
  · exact Or.inl (branch_weaken a549755813896 a549890031624 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a550292684808 ((3,2),false) (by decide +kernel) (by decide +kernel) r348)
  · exact Or.inl (branch_weaken a549755813896 a551903297544 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813896 a558345748488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a584115552264 ((4,1),false) (by decide +kernel) (by decide +kernel) r320)
  · exact Or.inl (branch_weaken a549755813896 a687194767368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a549755813896 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755813890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,3),false)}

def a549755814402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,3),false)}

def a549755846658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,3),false)}

theorem r586 : RobS (insert first (PHP 5 4)) 3 (↑a549755813890 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813890 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813890 a549755813898 (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813890 a549755813890 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813890 a549755813898 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813890 a549755813922 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813890 a549755814018 ((0,3),false) (by decide +kernel) (by decide +kernel) r317)
  · exact Or.inl (branch_weaken a549755813890 a549755814402 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755813890 a549755815938 ((1,1),false) (by decide +kernel) (by decide +kernel) r471)
  · exact Or.inl (branch_weaken a549755813890 a549755822082 ((1,2),false) (by decide +kernel) (by decide +kernel) r462)
  · exact Or.inl (branch_weaken a549755813890 a549755846658 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846658 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813890 a549755944962 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755813890 a549756338178 ((2,1),false) (by decide +kernel) (by decide +kernel) r419)
  · exact Or.inl (branch_weaken a549755813890 a549757911042 ((2,2),false) (by decide +kernel) (by decide +kernel) r412)
  · exact Or.inl (branch_weaken a549755813890 a549764202498 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813890 a549789368322 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755813890 a549890031618 ((3,1),false) (by decide +kernel) (by decide +kernel) r360)
  · exact Or.inl (branch_weaken a549755813890 a550292684802 ((3,2),false) (by decide +kernel) (by decide +kernel) r354)
  · exact Or.inl (branch_weaken a549755813890 a551903297538 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813890 a558345748482 ((4,0),false) (by decide +kernel) (by decide +kernel) r322)
  · exact Or.inl (branch_weaken a549755813890 a584115552258 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552258 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755813890 a687194767362 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755813890 a549755813890 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false)}

def a137438953992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,2),false)}

def a137438955528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,2),false)}

def a137438961672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false)}

theorem r587 : RobS (insert first (PHP 5 4)) 3 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953480 a137438953482 (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953480 a137438953482 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953480 a137438953480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953480 a137438953512 ((0,2),false) (by decide +kernel) (by decide +kernel) r318)
  · exact Or.inl (branch_weaken a137438953480 a137438953608 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953480 a137438953992 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438955522 a137438953992 (by decide +kernel) (by decide +kernel) r472))
  · exact Or.inl (branch_weaken a137438953480 a137438955528 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137438961672 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953480 a137438986248 ((1,3),false) (by decide +kernel) (by decide +kernel) r448)
  · exact Or.inl (branch_weaken a137438953480 a137439084552 ((2,0),false) (by decide +kernel) (by decide +kernel) r417)
  · exact Or.inl (branch_weaken a137438953480 a137439477768 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137441050632 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953480 a137447342088 ((2,3),false) (by decide +kernel) (by decide +kernel) r395)
  · exact Or.inl (branch_weaken a137438953480 a137472507912 ((3,0),false) (by decide +kernel) (by decide +kernel) r357)
  · exact Or.inl (branch_weaken a137438953480 a137573171208 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137975824392 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824392 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953480 a139586437128 ((3,3),false) (by decide +kernel) (by decide +kernel) r337)
  · exact Or.inl (branch_weaken a137438953480 a146028888072 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a171798691848 ((4,1),false) (by decide +kernel) (by decide +kernel) r321)
  · exact Or.inl (branch_weaken a137438953480 a137438953480 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953480 a687194767368 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a137438953474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false)}

def a137438953986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,2),false)}

def a137438961666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,2),false)}

theorem r588 : RobS (insert first (PHP 5 4)) 3 (↑a137438953474 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953474 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953474 a137438953482 (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953474 a137438953474 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953474 a137438953482 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953474 a137438953506 ((0,2),false) (by decide +kernel) (by decide +kernel) r319)
  · exact Or.inl (branch_weaken a137438953474 a137438953602 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953474 a137438953986 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953986 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137438953474 a137438955522 ((1,1),false) (by decide +kernel) (by decide +kernel) r472)
  · exact Or.inl (branch_weaken a137438953474 a137438961666 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961666 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953474 a137438986242 ((1,3),false) (by decide +kernel) (by decide +kernel) r449)
  · exact Or.inl (branch_weaken a137438953474 a137439084546 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137438953474 a137439477762 ((2,1),false) (by decide +kernel) (by decide +kernel) r420)
  · exact Or.inl (branch_weaken a137438953474 a137441050626 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050626 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953474 a137447342082 ((2,3),false) (by decide +kernel) (by decide +kernel) r396)
  · exact Or.inl (branch_weaken a137438953474 a137472507906 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137438953474 a137573171202 ((3,1),false) (by decide +kernel) (by decide +kernel) r361)
  · exact Or.inl (branch_weaken a137438953474 a137975824386 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824386 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953474 a139586437122 ((3,3),false) (by decide +kernel) (by decide +kernel) r338)
  · exact Or.inl (branch_weaken a137438953474 a146028888066 ((4,0),false) (by decide +kernel) (by decide +kernel) r323)
  · exact Or.inl (branch_weaken a137438953474 a171798691842 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691842 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137438953474 a137438953474 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953474 a687194767362 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) r479))

def a34359738376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false)}

def a34359738888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,1),false)}

def a34359740424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,1),false)}

def a34359746568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false)}

def a34359771144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,1),false)}

theorem r589 : RobS (insert first (PHP 5 4)) 3 (↑a34359738376 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34359738376 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738376 a34359738378 (by decide +kernel) r330)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738376 a34359738378 ((0,0),false) (by decide +kernel) (by decide +kernel) r330)
  · exact Or.inl (branch_weaken a34359738376 a34359738376 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738376 a34359738408 ((0,2),false) (by decide +kernel) (by decide +kernel) r328)
  · exact Or.inl (branch_weaken a34359738376 a34359738504 ((0,3),false) (by decide +kernel) (by decide +kernel) r326)
  · exact Or.inl (branch_weaken a34359738376 a34359738888 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738888 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34359738376 a34359740424 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740424 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359738376 a34359746568 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746568 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34359738376 a34359771144 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771144 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34359738376 a34359869448 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869448 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359738376 a34360262664 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262664 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34359738376 a34361835528 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835528 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359738376 a34368126984 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368126984 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359738376 a34393292808 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292808 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34359738376 a34493956104 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956104 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34359738376 a34896609288 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609288 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34359738376 a36507222024 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222024 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34359738376 a42949672968 ((4,0),false) (by decide +kernel) (by decide +kernel) r324)
  · exact Or.inl (branch_weaken a34359738376 a34359738376 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738376 a171798691848 ((4,2),false) (by decide +kernel) (by decide +kernel) r321)
  · exact Or.inl (branch_weaken a34359738376 a584115552264 ((4,3),false) (by decide +kernel) (by decide +kernel) r320)

def a8589934594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false)}

def a8589935106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false)}

def a8589936642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false)}

def a8589942786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false)}

def a8589967362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false)}

theorem r590 : RobS (insert first (PHP 5 4)) 3 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934594 a8589934602 (by decide +kernel) r331)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a8589934602 ((0,1),false) (by decide +kernel) (by decide +kernel) r331)
  · exact Or.inl (branch_weaken a8589934594 a8589934626 ((0,2),false) (by decide +kernel) (by decide +kernel) r329)
  · exact Or.inl (branch_weaken a8589934594 a8589934722 ((0,3),false) (by decide +kernel) (by decide +kernel) r327)
  · exact Or.inl (branch_weaken a8589934594 a8589935106 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8589934594 a8589936642 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8589934594 a8589942786 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942786 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8589934594 a8589967362 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967362 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8589934594 a8590065666 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8589934594 a8590458882 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8589934594 a8592031746 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8589934594 a8598323202 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8589934594 a8623489026 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8589934594 a8724152322 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8589934594 a9126805506 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805506 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8589934594 a10737418242 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a42949672962 ((4,1),false) (by decide +kernel) (by decide +kernel) r325)
  · exact Or.inl (branch_weaken a8589934594 a146028888066 ((4,2),false) (by decide +kernel) (by decide +kernel) r323)
  · exact Or.inl (branch_weaken a8589934594 a558345748482 ((4,3),false) (by decide +kernel) (by decide +kernel) r322)

def a8589934600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false)}

def a8589935112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,0),false)}

def a8589936648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,0),false)}

theorem r591 : RobS (insert first (PHP 5 4)) 3 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934600 a8589934602 (by decide +kernel) r331)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934600 a8589934602 ((0,0),false) (by decide +kernel) (by decide +kernel) r331)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a8589934632 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934600 a8589934728 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934600 a8589935112 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935112 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934600 a8589936648 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934600 a8589942792 ((1,2),false) (by decide +kernel) (by decide +kernel) r463)
  · exact Or.inl (branch_weaken a8589934600 a8589967368 ((1,3),false) (by decide +kernel) (by decide +kernel) r450)
  · exact Or.inl (branch_weaken a8589934600 a8590065672 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934600 a8590458888 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934600 a8592031752 ((2,2),false) (by decide +kernel) (by decide +kernel) r413)
  · exact Or.inl (branch_weaken a8589934600 a8598323208 ((2,3),false) (by decide +kernel) (by decide +kernel) r397)
  · exact Or.inl (branch_weaken a8589934600 a8623489032 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934600 a8724152328 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934600 a9126805512 ((3,2),false) (by decide +kernel) (by decide +kernel) r355)
  · exact Or.inl (branch_weaken a8589934600 a10737418248 ((3,3),false) (by decide +kernel) (by decide +kernel) r339)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a42949672968 ((4,1),false) (by decide +kernel) (by decide +kernel) r324)
  · exact Or.inl (branch_weaken a8589934600 a146028888072 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934600 a558345748488 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r591

end RUPResearch.KernelDominance6
