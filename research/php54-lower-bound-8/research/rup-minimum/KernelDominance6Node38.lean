import KernelDominance6Node37

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8388640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false)}

def a8389152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false)}

def a8390688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false)}

def a8396832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false)}

def a8421408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false)}

theorem r608 : RobS (insert first (PHP 5 4)) 3 (↑a8388640 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388640 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388640 a8388642 (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388640 a8388642 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388640 a8388648 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388640 a8388640 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388640 a8388768 ((0,3),false) (by decide +kernel) (by decide +kernel) r431)
  · exact Or.inl (branch_weaken a8388640 a8389152 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8396802 a8389152 (by decide +kernel) (by decide +kernel) r491))
  · exact Or.inl (branch_weaken a8388640 a8390688 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8396808 a8390688 (by decide +kernel) (by decide +kernel) r490))
  · exact Or.inl (branch_weaken a8388640 a8396832 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396832 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8388640 a8421408 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421408 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388640 a8519712 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519712 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8388640 a8912928 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912928 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8388640 a10485792 ((2,2),false) (by decide +kernel) (by decide +kernel) r376)
  · exact Or.inl (branch_weaken a8388640 a8388640 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388640 a41943072 ((3,0),false) (by decide +kernel) (by decide +kernel) r401)
  · exact Or.inl (branch_weaken a8388640 a142606368 ((3,1),false) (by decide +kernel) (by decide +kernel) r399)
  · exact Or.inl (branch_weaken a8388640 a545259552 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259552 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8388640 a2155872288 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872288 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388640 a8598323232 ((4,0),false) (by decide +kernel) (by decide +kernel) r375)
  · exact Or.inl (branch_weaken a8388640 a34368127008 ((4,1),false) (by decide +kernel) (by decide +kernel) r374)
  · exact Or.inl (branch_weaken a8388640 a137447342112 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342112 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8388640 a549764202528 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202528 a551911719018 (by decide +kernel) r485))

def a524416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false)}

def a524928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false)}

def a526464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false)}

def a532608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false)}

def a557184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false)}

theorem r609 : RobS (insert first (PHP 5 4)) 3 (↑a524416 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524416 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524416 a524418 (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524416 a524418 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524416 a524424 ((0,1),false) (by decide +kernel) (by decide +kernel) r437)
  · exact Or.inl (branch_weaken a524416 a524448 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a524448 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524416 a524416 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524416 a524928 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a557058 a524928 (by decide +kernel) (by decide +kernel) r494))
  · exact Or.inl (branch_weaken a524416 a526464 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526464 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524416 a532608 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a557088 a532608 (by decide +kernel) (by decide +kernel) r486))
  · exact Or.inl (branch_weaken a524416 a557184 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557184 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a655488 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a524416 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524416 a2621568 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a8913024 ((2,3),false) (by decide +kernel) (by decide +kernel) r377)
  · exact Or.inl (branch_weaken a524416 a34078848 ((3,0),false) (by decide +kernel) (by decide +kernel) r392)
  · exact Or.inl (branch_weaken a524416 a134742144 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524416 a537395328 ((3,2),false) (by decide +kernel) (by decide +kernel) r390)
  · exact Or.inl (branch_weaken a524416 a2148008064 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a8590459008 ((4,0),false) (by decide +kernel) (by decide +kernel) r385)
  · exact Or.inl (branch_weaken a524416 a34360262784 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262784 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524416 a137439477888 ((4,2),false) (by decide +kernel) (by decide +kernel) r381)
  · exact Or.inl (branch_weaken a524416 a549756338304 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a524320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false)}

def a524832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false)}

def a526368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false)}

def a532512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false)}

theorem r610 : RobS (insert first (PHP 5 4)) 3 (↑a524320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524320 a524322 (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524320 a524322 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524320 a524328 ((0,1),false) (by decide +kernel) (by decide +kernel) r438)
  · exact Or.inl (branch_weaken a524320 a524320 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524320 a524448 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a524448 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524320 a524832 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a532482 a524832 (by decide +kernel) (by decide +kernel) r495))
  · exact Or.inl (branch_weaken a524320 a526368 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526368 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524320 a532512 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532512 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a524320 a557088 ((1,3),false) (by decide +kernel) (by decide +kernel) r486)
  · exact Or.inl (branch_weaken a524320 a655392 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655392 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a524320 a524320 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524320 a2621472 ((2,2),false) (by decide +kernel) (by decide +kernel) r378)
  · exact Or.inl (branch_weaken a524320 a8912928 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912928 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a524320 a34078752 ((3,0),false) (by decide +kernel) (by decide +kernel) r422)
  · exact Or.inl (branch_weaken a524320 a134742048 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742048 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524320 a537395232 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395232 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a524320 a2148007968 ((3,3),false) (by decide +kernel) (by decide +kernel) r405)
  · exact Or.inl (branch_weaken a524320 a8590458912 ((4,0),false) (by decide +kernel) (by decide +kernel) r387)
  · exact Or.inl (branch_weaken a524320 a34360262688 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262688 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524320 a137439477792 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477792 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a524320 a549756338208 ((4,3),false) (by decide +kernel) (by decide +kernel) r382)

def a131200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false)}

def a131712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false)}

def a133248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false)}

def a139392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false)}

def a163968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false)}

theorem r611 : RobS (insert first (PHP 5 4)) 3 (↑a131200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131200 a131202 (by decide +kernel) r440)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131200 a131202 ((0,0),false) (by decide +kernel) (by decide +kernel) r440)
  · exact Or.inl (branch_weaken a131200 a131208 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131200 a131232 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a131232 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131200 a131200 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131200 a131712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131712 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131200 a133248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a163848 a133248 (by decide +kernel) (by decide +kernel) r492))
  · exact Or.inl (branch_weaken a131200 a139392 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a163872 a139392 (by decide +kernel) (by decide +kernel) r487))
  · exact Or.inl (branch_weaken a131200 a163968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163968 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a131200 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131200 a655488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a2228352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228352 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a8519808 ((2,3),false) (by decide +kernel) (by decide +kernel) r379)
  · exact Or.inl (branch_weaken a131200 a33685632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131200 a134348928 ((3,1),false) (by decide +kernel) (by decide +kernel) r394)
  · exact Or.inl (branch_weaken a131200 a537002112 ((3,2),false) (by decide +kernel) (by decide +kernel) r393)
  · exact Or.inl (branch_weaken a131200 a2147614848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a8590065792 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131200 a34359869568 ((4,1),false) (by decide +kernel) (by decide +kernel) r386)
  · exact Or.inl (branch_weaken a131200 a137439084672 ((4,2),false) (by decide +kernel) (by decide +kernel) r383)
  · exact Or.inl (branch_weaken a131200 a549755945088 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a131104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false)}

def a131616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false)}

def a133152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false)}

def a139296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false)}

theorem r612 : RobS (insert first (PHP 5 4)) 3 (↑a131104 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131104 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131104 a131106 (by decide +kernel) r441)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131104 a131106 ((0,0),false) (by decide +kernel) (by decide +kernel) r441)
  · exact Or.inl (branch_weaken a131104 a131112 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131104 a131104 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131104 a131232 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a131232 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131104 a131616 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131616 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131104 a133152 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139272 a133152 (by decide +kernel) (by decide +kernel) r493))
  · exact Or.inl (branch_weaken a131104 a139296 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139296 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a131104 a163872 ((1,3),false) (by decide +kernel) (by decide +kernel) r487)
  · exact Or.inl (branch_weaken a131104 a131104 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131104 a655392 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655392 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a131104 a2228256 ((2,2),false) (by decide +kernel) (by decide +kernel) r380)
  · exact Or.inl (branch_weaken a131104 a8519712 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519712 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a131104 a33685536 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685536 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131104 a134348832 ((3,1),false) (by decide +kernel) (by decide +kernel) r424)
  · exact Or.inl (branch_weaken a131104 a537002016 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002016 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a131104 a2147614752 ((3,3),false) (by decide +kernel) (by decide +kernel) r406)
  · exact Or.inl (branch_weaken a131104 a8590065696 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065696 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131104 a34359869472 ((4,1),false) (by decide +kernel) (by decide +kernel) r388)
  · exact Or.inl (branch_weaken a131104 a137439084576 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084576 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a131104 a549755944992 ((4,3),false) (by decide +kernel) (by decide +kernel) r384)

def a524296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false)}

def a524808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false)}

def a526344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false)}

def a532488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false)}

def a557064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false)}

theorem r613 : RobS (insert first (PHP 5 4)) 3 (↑a524296 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524296 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524296 a524298 (by decide +kernel) r439)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524296 a524298 ((0,0),false) (by decide +kernel) (by decide +kernel) r439)
  · exact Or.inl (branch_weaken a524296 a524296 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524296 a524328 ((0,2),false) (by decide +kernel) (by decide +kernel) r438)
  · exact Or.inl (branch_weaken a524296 a524424 ((0,3),false) (by decide +kernel) (by decide +kernel) r437)
  · exact Or.inl (branch_weaken a524296 a524808 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524808 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a524296 a526344 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a524296 a532488 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a524296 a557064 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557064 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a524296 a655368 ((2,0),false) (by decide +kernel) (by decide +kernel) r410)
  · exact Or.inl (branch_weaken a524296 a524296 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524296 a2621448 ((2,2),false) (by decide +kernel) (by decide +kernel) r409)
  · exact Or.inl (branch_weaken a524296 a8912904 ((2,3),false) (by decide +kernel) (by decide +kernel) r407)
  · exact Or.inl (branch_weaken a524296 a34078728 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a524296 a134742024 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a524296 a537395208 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395208 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a524296 a2148007944 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a524296 a8590458888 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a34360262664 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262664 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a524296 a137439477768 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a549756338184 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a131074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false)}

def a131586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false)}

def a133122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false)}

def a139266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false)}

def a163842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false)}

theorem r614 : RobS (insert first (PHP 5 4)) 3 (↑a131074 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131074 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131074 a131082 (by decide +kernel) r442)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131074 a131074 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131074 a131082 ((0,1),false) (by decide +kernel) (by decide +kernel) r442)
  · exact Or.inl (branch_weaken a131074 a131106 ((0,2),false) (by decide +kernel) (by decide +kernel) r441)
  · exact Or.inl (branch_weaken a131074 a131202 ((0,3),false) (by decide +kernel) (by decide +kernel) r440)
  · exact Or.inl (branch_weaken a131074 a131586 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a131074 a133122 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a131074 a139266 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139266 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a131074 a163842 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163842 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a131074 a131074 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131074 a655362 ((2,1),false) (by decide +kernel) (by decide +kernel) r418)
  · exact Or.inl (branch_weaken a131074 a2228226 ((2,2),false) (by decide +kernel) (by decide +kernel) r415)
  · exact Or.inl (branch_weaken a131074 a8519682 ((2,3),false) (by decide +kernel) (by decide +kernel) r408)
  · exact Or.inl (branch_weaken a131074 a33685506 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a131074 a134348802 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a131074 a537001986 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001986 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a131074 a2147614722 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a131074 a8590065666 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a131074 a34359869442 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869442 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a131074 a137439084546 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a131074 a549755944962 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) r479))

def a8388616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false)}

def a8389128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false)}

def a8390664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false)}

def a8421384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false)}

theorem r615 : RobS (insert first (PHP 5 4)) 3 (↑a8388616 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388616 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388616 a8388618 (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388616 a8388618 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388616 a8388616 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388616 a8388648 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388616 a8388744 ((0,3),false) (by decide +kernel) (by decide +kernel) r432)
  · exact Or.inl (branch_weaken a8388616 a8389128 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8390658 a8389128 (by decide +kernel) (by decide +kernel) r499))
  · exact Or.inl (branch_weaken a8388616 a8390664 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390664 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8388616 a8396808 ((1,2),false) (by decide +kernel) (by decide +kernel) r490)
  · exact Or.inl (branch_weaken a8388616 a8421384 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421384 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388616 a8519688 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8388616 a8912904 ((2,1),false) (by decide +kernel) (by decide +kernel) r407)
  · exact Or.inl (branch_weaken a8388616 a10485768 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485768 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8388616 a8388616 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388616 a41943048 ((3,0),false) (by decide +kernel) (by decide +kernel) r402)
  · exact Or.inl (branch_weaken a8388616 a142606344 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8388616 a545259528 ((3,2),false) (by decide +kernel) (by decide +kernel) r400)
  · exact Or.inl (branch_weaken a8388616 a2155872264 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388616 a8598323208 ((4,0),false) (by decide +kernel) (by decide +kernel) r397)
  · exact Or.inl (branch_weaken a8388616 a34368126984 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368126984 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8388616 a137447342088 ((4,2),false) (by decide +kernel) (by decide +kernel) r395)
  · exact Or.inl (branch_weaken a8388616 a549764202504 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r485))

def a8388610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false)}

def a8389122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false)}

def a8421378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false)}

theorem r616 : RobS (insert first (PHP 5 4)) 3 (↑a8388610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388610 a8388618 (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388610 a8388610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388610 a8388618 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388610 a8388642 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388610 a8388738 ((0,3),false) (by decide +kernel) (by decide +kernel) r433)
  · exact Or.inl (branch_weaken a8388610 a8389122 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389122 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8388610 a8390658 ((1,1),false) (by decide +kernel) (by decide +kernel) r499)
  · exact Or.inl (branch_weaken a8388610 a8396802 ((1,2),false) (by decide +kernel) (by decide +kernel) r491)
  · exact Or.inl (branch_weaken a8388610 a8421378 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421378 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388610 a8519682 ((2,0),false) (by decide +kernel) (by decide +kernel) r408)
  · exact Or.inl (branch_weaken a8388610 a8912898 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8388610 a10485762 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8388610 a8388610 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388610 a41943042 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8388610 a142606338 ((3,1),false) (by decide +kernel) (by decide +kernel) r404)
  · exact Or.inl (branch_weaken a8388610 a545259522 ((3,2),false) (by decide +kernel) (by decide +kernel) r403)
  · exact Or.inl (branch_weaken a8388610 a2155872258 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a8388610 a8598323202 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8388610 a34368126978 ((4,1),false) (by decide +kernel) (by decide +kernel) r398)
  · exact Or.inl (branch_weaken a8388610 a137447342082 ((4,2),false) (by decide +kernel) (by decide +kernel) r396)
  · exact Or.inl (branch_weaken a8388610 a549764202498 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r485))

def a2097160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false)}

def a2097672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false)}

def a2099208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false)}

def a2105352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false)}

theorem r617 : RobS (insert first (PHP 5 4)) 3 (↑a2097160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097160 a2097162 (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097160 a2097162 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097160 a2097160 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097160 a2097192 ((0,2),false) (by decide +kernel) (by decide +kernel) r435)
  · exact Or.inl (branch_weaken a2097160 a2097288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097160 a2097672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2099202 a2097672 (by decide +kernel) (by decide +kernel) r500))
  · exact Or.inl (branch_weaken a2097160 a2099208 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2097160 a2105352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097160 a2129928 ((1,3),false) (by decide +kernel) (by decide +kernel) r488)
  · exact Or.inl (branch_weaken a2097160 a2228232 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2097160 a2621448 ((2,1),false) (by decide +kernel) (by decide +kernel) r409)
  · exact Or.inl (branch_weaken a2097160 a2097160 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097160 a10485768 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485768 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2097160 a35651592 ((3,0),false) (by decide +kernel) (by decide +kernel) r423)
  · exact Or.inl (branch_weaken a2097160 a136314888 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2097160 a538968072 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968072 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097160 a2149580808 ((3,3),false) (by decide +kernel) (by decide +kernel) r421)
  · exact Or.inl (branch_weaken a2097160 a8592031752 ((4,0),false) (by decide +kernel) (by decide +kernel) r413)
  · exact Or.inl (branch_weaken a2097160 a34361835528 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835528 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2097160 a137441050632 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097160 a549757911048 ((4,3),false) (by decide +kernel) (by decide +kernel) r411)

def a131080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false)}

def a131592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false)}

def a133128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false)}

theorem r618 : RobS (insert first (PHP 5 4)) 3 (↑a131080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131080 a131082 (by decide +kernel) r442)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131080 a131082 ((0,0),false) (by decide +kernel) (by decide +kernel) r442)
  · exact Or.inl (branch_weaken a131080 a131080 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131080 a131112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131080 a131208 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131080 a131592 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131592 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131080 a133128 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a131080 a139272 ((1,2),false) (by decide +kernel) (by decide +kernel) r493)
  · exact Or.inl (branch_weaken a131080 a163848 ((1,3),false) (by decide +kernel) (by decide +kernel) r492)
  · exact Or.inl (branch_weaken a131080 a131080 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131080 a655368 ((2,1),false) (by decide +kernel) (by decide +kernel) r410)
  · exact Or.inl (branch_weaken a131080 a2228232 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a131080 a8519688 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a131080 a33685512 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131080 a134348808 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a131080 a537001992 ((3,2),false) (by decide +kernel) (by decide +kernel) r426)
  · exact Or.inl (branch_weaken a131080 a2147614728 ((3,3),false) (by decide +kernel) (by decide +kernel) r425)
  · exact Or.inl (branch_weaken a131080 a8590065672 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a131080 a34359869448 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869448 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a131080 a137439084552 ((4,2),false) (by decide +kernel) (by decide +kernel) r417)
  · exact Or.inl (branch_weaken a131080 a549755944968 ((4,3),false) (by decide +kernel) (by decide +kernel) r416)

def a2097154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false)}

def a2097666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false)}

def a2105346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false)}

theorem r619 : RobS (insert first (PHP 5 4)) 3 (↑a2097154 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097154 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097154 a2097162 (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097154 a2097154 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097154 a2097162 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097154 a2097186 ((0,2),false) (by decide +kernel) (by decide +kernel) r436)
  · exact Or.inl (branch_weaken a2097154 a2097282 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097154 a2097666 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097666 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2097154 a2099202 ((1,1),false) (by decide +kernel) (by decide +kernel) r500)
  · exact Or.inl (branch_weaken a2097154 a2105346 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105346 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097154 a2129922 ((1,3),false) (by decide +kernel) (by decide +kernel) r489)
  · exact Or.inl (branch_weaken a2097154 a2228226 ((2,0),false) (by decide +kernel) (by decide +kernel) r415)
  · exact Or.inl (branch_weaken a2097154 a2621442 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2097154 a2097154 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097154 a10485762 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2097154 a35651586 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2097154 a136314882 ((3,1),false) (by decide +kernel) (by decide +kernel) r429)
  · exact Or.inl (branch_weaken a2097154 a538968066 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968066 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097154 a2149580802 ((3,3),false) (by decide +kernel) (by decide +kernel) r427)
  · exact Or.inl (branch_weaken a2097154 a8592031746 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2097154 a34361835522 ((4,1),false) (by decide +kernel) (by decide +kernel) r414)
  · exact Or.inl (branch_weaken a2097154 a137441050626 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050626 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097154 a549757911042 ((4,3),false) (by decide +kernel) (by decide +kernel) r412)

def a524290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false)}

def a524802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false)}

def a526338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false)}

theorem r620 : RobS (insert first (PHP 5 4)) 3 (↑a524290 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524290 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524290 a524298 (by decide +kernel) r439)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524290 a524290 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524290 a524298 ((0,1),false) (by decide +kernel) (by decide +kernel) r439)
  · exact Or.inl (branch_weaken a524290 a524322 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524290 a524418 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524290 a524802 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a524290 a526338 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524290 a532482 ((1,2),false) (by decide +kernel) (by decide +kernel) r495)
  · exact Or.inl (branch_weaken a524290 a557058 ((1,3),false) (by decide +kernel) (by decide +kernel) r494)
  · exact Or.inl (branch_weaken a524290 a655362 ((2,0),false) (by decide +kernel) (by decide +kernel) r418)
  · exact Or.inl (branch_weaken a524290 a524290 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524290 a2621442 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a524290 a8912898 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a524290 a34078722 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a524290 a134742018 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524290 a537395202 ((3,2),false) (by decide +kernel) (by decide +kernel) r430)
  · exact Or.inl (branch_weaken a524290 a2148007938 ((3,3),false) (by decide +kernel) (by decide +kernel) r428)
  · exact Or.inl (branch_weaken a524290 a8590458882 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a524290 a34360262658 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262658 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a524290 a137439477762 ((4,2),false) (by decide +kernel) (by decide +kernel) r420)
  · exact Or.inl (branch_weaken a524290 a549756338178 ((4,3),false) (by decide +kernel) (by decide +kernel) r419)

def a32896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false)}

def a33408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false)}

def a34944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false)}

def a41088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false)}

theorem r621 : RobS (insert first (PHP 5 4)) 3 (↑a32896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32896 a32898 (by decide +kernel) r447)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32896 a32898 ((0,0),false) (by decide +kernel) (by decide +kernel) r447)
  · exact Or.inl (branch_weaken a32896 a32904 ((0,1),false) (by decide +kernel) (by decide +kernel) r446)
  · exact Or.inl (branch_weaken a32896 a32928 ((0,2),false) (by decide +kernel) (by decide +kernel) r445)
  · exact Or.inl (branch_weaken a32896 a32896 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32896 a33408 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32898 a33408 (by decide +kernel) (by decide +kernel) r447))
  · exact Or.inl (branch_weaken a32896 a34944 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32904 a34944 (by decide +kernel) (by decide +kernel) r446))
  · exact Or.inl (branch_weaken a32896 a41088 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32928 a41088 (by decide +kernel) (by decide +kernel) r445))
  · exact Or.inl (branch_weaken a32896 a32896 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32896 a163968 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163968 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a557184 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557184 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a2130048 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130048 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a8421504 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421504 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a33587328 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587328 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a134250624 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250624 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a536903808 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903808 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a2147516544 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516544 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a8589967488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a34359771264 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771264 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a137438986368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a549755846784 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846784 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a32800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false)}

def a33312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false)}

def a34848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false)}

def a40992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false)}

theorem r622 : RobS (insert first (PHP 5 4)) 3 (↑a32800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32800 a32802 (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32800 a32802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32800 a32808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32800 a32800 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32800 a32928 ((0,3),false) (by decide +kernel) (by decide +kernel) r445)
  · exact Or.inl (branch_weaken a32800 a33312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33312 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a32800 a34848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34848 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a32800 a40992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8352 a40992 (by decide +kernel) (by decide +kernel) r458))
  · exact Or.inl (branch_weaken a32800 a32800 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32800 a163872 ((2,0),false) (by decide +kernel) (by decide +kernel) r487)
  · exact Or.inl (branch_weaken a32800 a557088 ((2,1),false) (by decide +kernel) (by decide +kernel) r486)
  · exact Or.inl (branch_weaken a32800 a2129952 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129952 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a32800 a8421408 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421408 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32800 a33587232 ((3,0),false) (by decide +kernel) (by decide +kernel) r454)
  · exact Or.inl (branch_weaken a32800 a134250528 ((3,1),false) (by decide +kernel) (by decide +kernel) r452)
  · exact Or.inl (branch_weaken a32800 a536903712 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903712 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a32800 a2147516448 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516448 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32800 a8589967392 ((4,0),false) (by decide +kernel) (by decide +kernel) r444)
  · exact Or.inl (branch_weaken a32800 a34359771168 ((4,1),false) (by decide +kernel) (by decide +kernel) r443)
  · exact Or.inl (branch_weaken a32800 a137438986272 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986272 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a32800 a549755846688 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846688 a551911719018 (by decide +kernel) r485))

def a32776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false)}

def a33288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false)}

def a34824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false)}

def a40968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false)}

theorem r623 : RobS (insert first (PHP 5 4)) 3 (↑a32776 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32776 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32776 a32778 (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32776 a32778 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32776 a32776 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32776 a32808 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32776 a32904 ((0,3),false) (by decide +kernel) (by decide +kernel) r446)
  · exact Or.inl (branch_weaken a32776 a33288 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33288 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a32776 a34824 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2184 a34824 (by decide +kernel) (by decide +kernel) r465))
  · exact Or.inl (branch_weaken a32776 a40968 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a40968 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a32776 a32776 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32776 a163848 ((2,0),false) (by decide +kernel) (by decide +kernel) r492)
  · exact Or.inl (branch_weaken a32776 a557064 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557064 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a32776 a2129928 ((2,2),false) (by decide +kernel) (by decide +kernel) r488)
  · exact Or.inl (branch_weaken a32776 a8421384 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421384 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32776 a33587208 ((3,0),false) (by decide +kernel) (by decide +kernel) r455)
  · exact Or.inl (branch_weaken a32776 a134250504 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250504 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a32776 a536903688 ((3,2),false) (by decide +kernel) (by decide +kernel) r453)
  · exact Or.inl (branch_weaken a32776 a2147516424 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516424 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32776 a8589967368 ((4,0),false) (by decide +kernel) (by decide +kernel) r450)
  · exact Or.inl (branch_weaken a32776 a34359771144 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771144 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a32776 a137438986248 ((4,2),false) (by decide +kernel) (by decide +kernel) r448)
  · exact Or.inl (branch_weaken a32776 a549755846664 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846664 a551911719018 (by decide +kernel) r485))

#print axioms r623

end RUPResearch.KernelDominance6
