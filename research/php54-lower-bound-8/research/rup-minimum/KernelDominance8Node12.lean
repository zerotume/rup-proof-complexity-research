import KernelDominance8Node11

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2147614720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false)}

def a2147614722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,3),false)}

def a2147614752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false)}

def a2147614848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,3),false)}

def a2147615232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,3),false)}

def a2147616768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,3),false)}

def a2147622912 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,3),false)}

def a2147647488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,3),false)}

def a2149711872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false)}

def a2684485632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false)}

def a10737549312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,0),false)}

def a36507353088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,1),false)}

def a139586568192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,2),false)}

theorem r192 : RobS (insert first (PHP 5 4)) 3 (↑a2147614720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147614720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614720 a2147614722 (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614720 a2147614722 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147614728 ((0,1),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a2147614720 a2147614752 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549755944968 a2147614752 (by decide +kernel) (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a2147614720 a2147614848 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147615232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615232 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_31024 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147616768 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147614728 a2147616768 (by decide +kernel) (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a2147614720 a2147622912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a549755944968 a2147622912 (by decide +kernel) (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a2147614720 a2147647488 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147614720 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614720 a2148139008 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2149711872 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711872 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2156003328 ((2,3),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a2147614720 a2181169152 ((3,0),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a2147614720 a2281832448 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2684485632 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a2684485632) (by decide +kernel) (transport p5_32014 p4_2301 a8202 a2684485632 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2147614720 a2147614720 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614720 a10737549312 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549312 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a36507353088 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507353088) (by decide +kernel) (transport p5_24301 p4_0132 a2099202 a36507353088 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2147614720 a139586568192 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549890162688 a139586568192 (by decide +kernel) (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2147614720 a551903428608 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8590458880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false)}

def a8590458882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false)}

def a8590458888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,0),false)}

def a8590458912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,0),false)}

def a8590459392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,0),false)}

def a8590460928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,0),false)}

def a8590467072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,0),false)}

def a8590491648 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,0),false)}

def a9127329792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false)}

def a42950197248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,1),false)}

theorem r193 : RobS (insert first (PHP 5 4)) 3 (↑a8590458880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8590458880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590458880 a8590458882 (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r166))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590458880 a8590458882 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8590458880 a8590458888 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a8590458880 a8590458912 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a35651592 a8590458912 (by decide +kernel) (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8590458880 a8590459008 ((0,3),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a8590458880 a8590459392 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459392 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8590458880 a8590460928 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590460928 a713099315208 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a8590458880 a8590467072 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a35651592 a8590467072 (by decide +kernel) (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8590458880 a8590491648 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8590459008 a8590491648 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a8590458880 a8590589952 ((2,0),false) (by decide +kernel) (by decide +kernel) r76)
  · exact Or.inl (branch_weaken a8590458880 a8590458880 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458880 a8592556032 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8590458880 a8598847488 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847488 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8590458880 a8624013312 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8590458880 a8724676608 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676608 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a8590458880 a9127329792 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a9127329792) (by decide +kernel) (transport p5_42301 p4_0123 a2099202 a9127329792 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8590458880 a10737942528 ((3,3),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a8590458880 a8590458880 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458880 a42950197248 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42950197248) (by decide +kernel) (transport p5_42013 p4_1023 a522 a42950197248 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8590458880 a146029412352 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412352 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a8590458880 a558346272768 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

def a2147483776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false)}

def a2147483808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false)}

def a2147484288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,3),false)}

def a2147485824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,3),false)}

def a2147491968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,3),false)}

def a2147516544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,3),false)}

def a2149580928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,3),false)}

def a2684354688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false)}

def a10737418368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,0),false)}

def a36507222144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,1),false)}

def a139586437248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,2),false)}

theorem r194 : RobS (insert first (PHP 5 4)) 3 (↑a2147483776 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483776 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483776 a2147483778 (by decide +kernel) r96)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483776 a2147483778 ((0,0),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a2147483776 a2147483784 ((0,1),false) (by decide +kernel) (by decide +kernel) r93)
  · exact Or.inl (branch_weaken a2147483776 a2147483808 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549755814024 a2147483808 (by decide +kernel) (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2147483776 a2147483776 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483776 a2147484288 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484288 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a2147483776 a2147485824 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485824 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a2147483776 a2147491968 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491968 a551911713408 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a2147483776 a2147516544 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516544 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2147614848 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2148008064 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2149580928 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580928 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2155872384 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a2147483776 a2181038208 ((3,0),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a2147483776 a2281701504 ((3,1),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a2147483776 a2684354688 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a2684354688) (by decide +kernel) (transport p5_30124 p4_3201 a522 a2684354688 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2147483776 a2147483776 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483776 a10737418368 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a36507222144 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507222144) (by decide +kernel) (transport p5_03412 p4_3102 a524802 a36507222144 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2147483776 a139586437248 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437248 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a551903297664 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))

def a134217856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false)}

def a134217858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false)}

def a134217888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false)}

def a134218368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false)}

def a134219904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false)}

def a134226048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false)}

def a134250624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false)}

def a136315008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false)}

def a671088768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false)}

def a8724152448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false)}

def a34493956224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,1),false)}

theorem r195 : RobS (insert first (PHP 5 4)) 3 (↑a134217856 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217856 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217856 a134217858 (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217856 a134217858 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134217864 ((0,1),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a134217856 a134217888 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217888 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134217856 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217856 a134218368 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134250498 a134218368 (by decide +kernel) (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217856 a134219904 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219904 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134226048 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a137438986248 a134226048 (by decide +kernel) (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a134217856 a134250624 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250624 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134348928 ((2,0),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a134217856 a134742144 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a136315008 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137439477888 a136315008 (by decide +kernel) (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a134217856 a142606464 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a167772288 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134217856 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217856 a671088768 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a671088768) (by decide +kernel) (transport p5_30124 p4_1230 a8202 a671088768 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a134217856 a2281701504 ((3,3),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a134217856 a8724152448 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137472508032 a8724152448 (by decide +kernel) (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a134217856 a34493956224 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34493956224) (by decide +kernel) (transport p5_34012 p4_1302 a524802 a34493956224 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134217856 a137573171328 ((4,2),false) (by decide +kernel) (by decide +kernel) r89)
  · exact Or.inl (branch_weaken a134217856 a549890031744 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a33554560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false)}

def a33554568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false)}

def a33554592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false)}

def a33555072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false)}

def a33556608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false)}

def a33562752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false)}

def a33587328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false)}

def a35651712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false)}

def a570425472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false)}

def a34393292928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false)}

theorem r196 : RobS (insert first (PHP 5 4)) 3 (↑a33554560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554560 a33554562 (by decide +kernel) r101)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554560 a33554562 ((0,0),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a33554560 a33554568 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554560 a33554592 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554592 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554560 a33554560 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554560 a33555072 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555072 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554560 a33556608 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33587208 a33556608 (by decide +kernel) (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a33554560 a33562752 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8589967368 a33562752 (by decide +kernel) (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a33554560 a33587328 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587328 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a33685632 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554560 a34078848 ((2,1),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a33554560 a35651712 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8590459008 a35651712 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a33554560 a41943168 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a33554560 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554560 a167772288 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a570425472 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a570425472) (by decide +kernel) (transport p5_30124 p4_0231 a8202 a570425472 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a33554560 a2181038208 ((3,3),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a33554560 a8623489152 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554560 a34393292928 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393292928) (by decide +kernel) (transport p5_34012 p4_0132 a2099202 a34393292928 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a33554560 a137472508032 ((4,2),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a33554560 a549789368448 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2147483656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false)}

def a2147483658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false)}

def a2147483688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false)}

def a2147484168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,3),false)}

def a2147485704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false)}

def a2147516424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,3),false)}

def a2684354568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false)}

def a36507222024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,1),false)}

theorem r197 : RobS (insert first (PHP 5 4)) 3 (↑a2147483656 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483656 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483656 a2147483658 (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483656 a2147483658 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2147483656 a2147483656 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483656 a2147483688 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2147483656 a2147483784 ((0,3),false) (by decide +kernel) (by decide +kernel) r93)
  · exact Or.inl (branch_weaken a2147483656 a2147484168 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147485698 a2147484168 (by decide +kernel) (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a2147483656 a2147485704 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485704 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483656 a2147491848 ((1,2),false) (by decide +kernel) (by decide +kernel) r151)
  · exact Or.inl (branch_weaken a2147483656 a2147516424 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516424 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2147483656 a2147614728 ((2,0),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a2147483656 a2148007944 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483656 a2149580808 ((2,2),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a2147483656 a2155872264 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2147483656 a2181038088 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483656 a2281701384 ((3,1),false) (by decide +kernel) (by decide +kernel) r91)
  · exact Or.inl (branch_weaken a2147483656 a2684354568 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a2684354568) (by decide +kernel) (transport p5_30124 p4_2310 a8202 a2684354568 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2147483656 a2147483656 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483656 a10737418248 ((4,0),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a2147483656 a36507222024 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507222024) (by decide +kernel) (transport p5_04312 p4_1302 a524802 a36507222024 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2147483656 a139586437128 ((4,2),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a2147483656 a551903297544 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r167))

def a134217736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false)}

def a134218248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false)}

def a134219784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false)}

def a134225928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false)}

def a134250504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false)}

def a136314888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false)}

def a671088648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false)}

def a8724152328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,0),false)}

def a34493956104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,1),false)}

theorem r198 : RobS (insert first (PHP 5 4)) 3 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217736 a134217738 (by decide +kernel) r98)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217736 a134217738 ((0,0),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a134217768 ((0,2),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a134217736 a134217864 ((0,3),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a134217736 a134218248 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218248 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134219784 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134225928 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134250504 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250504 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134348808 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134742024 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a136314888 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a142606344 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a167772168 ((3,0),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a671088648 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a671088648) (by decide +kernel) (transport p5_30124 p4_1203 a522 a671088648 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a134217736 a2281701384 ((3,3),false) (by decide +kernel) (by decide +kernel) r91)
  · exact Or.inl (branch_weaken a134217736 a8724152328 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a134217736 a34493956104 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34493956104) (by decide +kernel) (transport p5_03412 p4_1023 a131586 a34493956104 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a134217736 a137573171208 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a134217736 a549890031624 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

def a33554440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false)}

def a33554472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false)}

def a33554952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false)}

def a33556488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false)}

def a570425352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false)}

def a34393292808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false)}

theorem r199 : RobS (insert first (PHP 5 4)) 3 (↑a33554440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554440 a33554442 (by decide +kernel) r102)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554440 a33554442 ((0,0),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a33554440 a33554440 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554440 a33554472 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554440 a33554568 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554440 a33554952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554952 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554440 a33556488 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a33562632 ((1,2),false) (by decide +kernel) (by decide +kernel) r153)
  · exact Or.inl (branch_weaken a33554440 a33587208 ((1,3),false) (by decide +kernel) (by decide +kernel) r142)
  · exact Or.inl (branch_weaken a33554440 a33685512 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554440 a34078728 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a35651592 ((2,2),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a33554440 a41943048 ((2,3),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a33554440 a33554440 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554440 a167772168 ((3,1),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a33554440 a570425352 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a570425352) (by decide +kernel) (transport p5_30124 p4_0213 a8202 a570425352 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a33554440 a2181038088 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a8623489032 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33554440 a34393292808 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393292808) (by decide +kernel) (transport p5_04312 p4_1023 a524802 a34393292808 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33554440 a137472507912 ((4,2),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a33554440 a549789368328 ((4,3),false) (by decide +kernel) (by decide +kernel) r104)

def a136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false)}

def a648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false)}

def a8328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false)}

def a131208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false)}

def a2097288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false)}

def a536871048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false)}

def a8589934728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false)}

def a34359738504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false)}

def a137438953608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,2),false)}

def a137977929882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r200 : RobS (insert first (PHP 5 4)) 3 (↑a136 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a136 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136 a137977929882 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a136 a136 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136 a8623620777 ((0,2),false) (by decide +kernel) (by decide +kernel) r168)
  · exact Or.inl (branch_weaken a136 a136 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136 a648 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a648 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a136 a2184 ((1,1),false) (by decide +kernel) (by decide +kernel) r148)
  · exact Or.inl (branch_weaken a136 a8328 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136 a32904 ((1,3),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a136 a131208 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a136 a524424 ((2,1),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a136 a2097288 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136 a8388744 ((2,3),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a136 a33554568 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a136 a134217864 ((3,1),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a136 a536871048 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536871048) (by decide +kernel) (transport p5_03124 p4_1320 a8202 a536871048 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a136 a2147483784 ((3,3),false) (by decide +kernel) (by decide +kernel) r93)
  · exact Or.inl (branch_weaken a136 a8589934728 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a136 a34359738504 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738504) (by decide +kernel) (transport p5_04123 p4_1302 a522 a34359738504 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a136 a137438953608 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136 a549755814024 ((4,3),false) (by decide +kernel) (by decide +kernel) r95)

def a40 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false)}

def a552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false)}

def a8232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false)}

def a32808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false)}

def a131112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false)}

def a2097192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false)}

def a8388648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false)}

def a536870952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false)}

def a8589934632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,0),false)}

def a34359738408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false)}

def a137438953512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,2),false)}

def a549755813928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,3),false)}

theorem r201 : RobS (insert first (PHP 5 4)) 3 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a40 a551911719018 (by decide +kernel) r167)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a40 a551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) r167)
  · exact Or.inl (branch_weaken a40 a40 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a40 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) r168)
  · exact Or.inl (branch_weaken a40 a552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a40 a2088 ((1,1),false) (by decide +kernel) (by decide +kernel) r149)
  · exact Or.inl (branch_weaken a40 a8232 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a40 a32808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a40 a131112 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a40 a524328 ((2,1),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a40 a2097192 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524328 a2097192 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a40 a8388648 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a40 a33554472 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a40 a134217768 ((3,1),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a40 a536870952 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536870952) (by decide +kernel) (transport p5_03124 p4_2103 a522 a536870952 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a40 a2147483688 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a40 a8589934632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a40 a34359738408 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738408) (by decide +kernel) (transport p5_04123 p4_1203 a522 a34359738408 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a40 a137438953512 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217768 a137438953512 (by decide +kernel) (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a40 a549755813928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r167))

def a130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false)}

def a2178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false)}

def a8322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false)}

def a524418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false)}

def a2097282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false)}

def a536871042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false)}

def a8589934722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false)}

def a34359738498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false)}

def a137438953602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,2),false)}

def a549755814018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,3),false)}

theorem r202 : RobS (insert first (PHP 5 4)) 3 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a130 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a130 a130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a137977929882 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a130 a34494482598 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a130 a130 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a642 ((1,0),false) (by decide +kernel) (by decide +kernel) r154)
  · exact Or.inl (branch_weaken a130 a2178 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a8322 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8322 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a32898 ((1,3),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a130 a131202 ((2,0),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a130 a524418 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a2097282 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a8388738 ((2,3),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a130 a33554562 ((3,0),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a130 a134217858 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a536871042 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536871042) (by decide +kernel) (transport p5_03124 p4_0321 a8202 a536871042 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a130 a2147483778 ((3,3),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a130 a8589934722 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a33554562 a8589934722 (by decide +kernel) (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a130 a34359738498 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738498) (by decide +kernel) (transport p5_04123 p4_0312 a8202 a34359738498 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a130 a137438953602 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a549755814018 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2147483778 a549755814018 (by decide +kernel) (by decide +kernel) r96))

def a10 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false)}

def a32778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false)}

def a2097162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false)}

def a8388618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false)}

def a536870922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false)}

def a34359738378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false)}

def a137438953482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,2),false)}

def a549755813898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,3),false)}

theorem r203 : RobS (insert first (PHP 5 4)) 3 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10 a551911719018 (by decide +kernel) r167)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10 a10 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a10 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) r167)
  · exact Or.inl (branch_weaken a10 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a10 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) r155)
  · exact Or.inl (branch_weaken a10 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) r150)
  · exact Or.inl (branch_weaken a10 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a10 a131082 ((2,0),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a10 a524298 ((2,1),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a10 a2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a10 a33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a10 a134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a10 a536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536870922) (by decide +kernel) (transport p5_03124 p4_0123 a8202 a536870922 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a10 a2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a10 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a10 a34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738378) (by decide +kernel) (transport p5_04123 p4_1023 a522 a34359738378 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a10 a137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r167))

def a549755813896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,3),false)}

def a549755814408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,3),false)}

def a549755815944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,3),false)}

def a549755822088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,3),false)}

def a549755846664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,3),false)}

def a549764202504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,3),false)}

def a550292684808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,3),false)}

def a558345748488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,3),false)}

def a584115552264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false),((4,3),false)}

def a687194767368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false),((4,3),false)}

theorem r204 : RobS (insert first (PHP 5 4)) 3 (↑a549755813896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813896 a549755813898 (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813896 a549755813898 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a549755813896 a549755813896 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813896 a549755813928 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a549755813896 a549755814024 ((0,3),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a549755813896 a549755814408 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755815938 a549755814408 (by decide +kernel) (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a549755813896 a549755815944 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549755813896 a549755822088 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2147491848 a549755822088 (by decide +kernel) (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a549755813896 a549755846664 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846664 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a549755813896 a549755944968 ((2,0),false) (by decide +kernel) (by decide +kernel) r139)
  · exact Or.inl (branch_weaken a549755813896 a549756338184 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549755813896 a549757911048 ((2,2),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a549755813896 a549764202504 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a549755813896 a549789368328 ((3,0),false) (by decide +kernel) (by decide +kernel) r104)
  · exact Or.inl (branch_weaken a549755813896 a549890031624 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549755813896 a550292684808 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a550292684808) (by decide +kernel) (transport p5_03412 p4_1230 a2099202 a550292684808 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a549755813896 a551903297544 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a549755813896 a558345748488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549755813896 a584115552264 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115552264) (by decide +kernel) (transport p5_40123 p4_1302 a522 a584115552264 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549755813896 a687194767368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549755813896 a549755813896 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2147483650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false)}

def a2147483682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false)}

def a2147484162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false)}

def a2147491842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false)}

def a2147516418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,3),false)}

def a2149580802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false)}

def a2684354562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((3,3),false)}

def a10737418242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false)}

def a36507222018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,1),false)}

def a139586437122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,2),false)}

theorem r205 : RobS (insert first (PHP 5 4)) 3 (↑a2147483650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483650 a2147483658 (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483650 a2147483650 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483650 a2147483658 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2147483650 a2147483682 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2147483650 a2147483778 ((0,3),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a2147483650 a2147484162 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484162 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483650 a2147485698 ((1,1),false) (by decide +kernel) (by decide +kernel) r152)
  · exact Or.inl (branch_weaken a2147483650 a2147491842 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549755815938 a2147491842 (by decide +kernel) (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a2147483650 a2147516418 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516418 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2147483650 a2147614722 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483650 a2148007938 ((2,1),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a2147483650 a2149580802 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549756338178 a2149580802 (by decide +kernel) (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2147483650 a2155872258 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2147483650 a2181038082 ((3,0),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a2147483650 a2281701378 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483650 a2684354562 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a2684354562) (by decide +kernel) (transport p5_30124 p4_2301 a8202 a2684354562 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2147483650 a2147483650 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483650 a10737418242 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483650 a36507222018 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507222018) (by decide +kernel) (transport p5_04312 p4_0132 a2099202 a36507222018 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2147483650 a139586437122 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549890031618 a139586437122 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a2147483650 a551903297538 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r167))

def a137438953480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false)}

def a137438953992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,2),false)}

def a137438955528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,2),false)}

def a137438961672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false)}

def a137441050632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,2),false)}

def a137975824392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,2),false)}

def a146028888072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,2),false)}

def a171798691848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false),((4,2),false)}

theorem r206 : RobS (insert first (PHP 5 4)) 3 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953480 a137438953482 (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953480 a137438953482 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137438953480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953480 a137438953512 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217768 a137438953512 (by decide +kernel) (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137438953480 a137438953608 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137438953992 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438955522 a137438953992 (by decide +kernel) (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a137438953480 a137438955528 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137438953480 a137438961672 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137438986248 ((1,3),false) (by decide +kernel) (by decide +kernel) r145)
  · exact Or.inl (branch_weaken a137438953480 a137439084552 ((2,0),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a137438953480 a137439477768 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137438953480 a137441050632 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137447342088 ((2,3),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a137438953480 a137472507912 ((3,0),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a137438953480 a137573171208 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137438953480 a137975824392 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137975824392) (by decide +kernel) (transport p5_34012 p4_2103 a524802 a137975824392 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a137438953480 a139586437128 ((3,3),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a137438953480 a146028888072 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137438953480 a171798691848 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171798691848) (by decide +kernel) (transport p5_40123 p4_1203 a522 a171798691848 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137438953480 a137438953480 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953480 a687194767368 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

def a134217730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false)}

def a134217762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false)}

def a134218242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false)}

def a134219778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false)}

def a134225922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false)}

def a136314882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false)}

def a671088642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false)}

def a8724152322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false)}

def a34493956098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false)}

theorem r207 : RobS (insert first (PHP 5 4)) 3 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217730 a134217738 (by decide +kernel) r98)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217730 a134217730 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a134217738 ((0,1),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a134217730 a134217762 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134217858 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134218242 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134219778 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134225922 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137438955522 a134225922 (by decide +kernel) (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a134217730 a134250498 ((1,3),false) (by decide +kernel) (by decide +kernel) r146)
  · exact Or.inl (branch_weaken a134217730 a134348802 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134742018 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a136314882 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137439477762 a136314882 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a134217730 a142606338 ((2,3),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a134217730 a167772162 ((3,0),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a134217730 a134217730 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a671088642 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a671088642) (by decide +kernel) (transport p5_30124 p4_1203 a8202 a671088642 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a134217730 a2281701378 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a8724152322 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a34493956098 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34493956098) (by decide +kernel) (transport p5_34012 p4_1023 a524802 a34493956098 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134217730 a137573171202 ((4,2),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a134217730 a549890031618 ((4,3),false) (by decide +kernel) (by decide +kernel) r106)

#print axioms r207

end RUPResearch.KernelDominance8
