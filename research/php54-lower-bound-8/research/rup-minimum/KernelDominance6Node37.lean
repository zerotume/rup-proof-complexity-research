import KernelDominance6Node36

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a34359738370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false)}

def a34359738882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,1),false)}

def a34359740418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false)}

theorem r592 : RobS (insert first (PHP 5 4)) 3 (↑a34359738370 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34359738370 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738370 a34359738378 (by decide +kernel) r330)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738370 a34359738370 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738370 a34359738378 ((0,1),false) (by decide +kernel) (by decide +kernel) r330)
  · exact Or.inl (branch_weaken a34359738370 a34359738402 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738402 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738370 a34359738498 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738498 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738370 a34359738882 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738882 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34359738370 a34359740418 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740418 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738370 a34359746562 ((1,2),false) (by decide +kernel) (by decide +kernel) r464)
  · exact Or.inl (branch_weaken a34359738370 a34359771138 ((1,3),false) (by decide +kernel) (by decide +kernel) r451)
  · exact Or.inl (branch_weaken a34359738370 a34359869442 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869442 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34359738370 a34360262658 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262658 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738370 a34361835522 ((2,2),false) (by decide +kernel) (by decide +kernel) r414)
  · exact Or.inl (branch_weaken a34359738370 a34368126978 ((2,3),false) (by decide +kernel) (by decide +kernel) r398)
  · exact Or.inl (branch_weaken a34359738370 a34393292802 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34359738370 a34493956098 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738370 a34896609282 ((3,2),false) (by decide +kernel) (by decide +kernel) r356)
  · exact Or.inl (branch_weaken a34359738370 a36507222018 ((3,3),false) (by decide +kernel) (by decide +kernel) r340)
  · exact Or.inl (branch_weaken a34359738370 a42949672962 ((4,0),false) (by decide +kernel) (by decide +kernel) r325)
  · exact Or.inl (branch_weaken a34359738370 a34359738370 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738370 a171798691842 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691842 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34359738370 a584115552258 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552258 a725883159042 (by decide +kernel) r479))

def a2147483680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false)}

def a2147484192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,3),false)}

def a2147485728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,3),false)}

def a2147491872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,3),false)}

def a2147516448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,3),false)}

theorem r593 : RobS (insert first (PHP 5 4)) 3 (↑a2147483680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483680 a2147483682 (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483680 a2147483682 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483680 a2147483688 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483680 a2147483680 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483680 a2147483808 ((0,3),false) (by decide +kernel) (by decide +kernel) r334)
  · exact Or.inl (branch_weaken a2147483680 a2147484192 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147491842 a2147484192 (by decide +kernel) (by decide +kernel) r474))
  · exact Or.inl (branch_weaken a2147483680 a2147485728 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147491848 a2147485728 (by decide +kernel) (by decide +kernel) r473))
  · exact Or.inl (branch_weaken a2147483680 a2147491872 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491872 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a2147516448 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516448 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483680 a2147614752 ((2,0),false) (by decide +kernel) (by decide +kernel) r406)
  · exact Or.inl (branch_weaken a2147483680 a2148007968 ((2,1),false) (by decide +kernel) (by decide +kernel) r405)
  · exact Or.inl (branch_weaken a2147483680 a2149580832 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580832 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a2155872288 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872288 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483680 a2181038112 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038112 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a2281701408 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701408 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a2684354592 ((3,2),false) (by decide +kernel) (by decide +kernel) r341)
  · exact Or.inl (branch_weaken a2147483680 a2147483680 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483680 a10737418272 ((4,0),false) (by decide +kernel) (by decide +kernel) r333)
  · exact Or.inl (branch_weaken a2147483680 a36507222048 ((4,1),false) (by decide +kernel) (by decide +kernel) r332)
  · exact Or.inl (branch_weaken a2147483680 a139586437152 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437152 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a551903297568 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297568 a551911719018 (by decide +kernel) r485))

def a2147483656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false)}

def a2147484168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,3),false)}

def a2147485704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false)}

def a2147516424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,3),false)}

theorem r594 : RobS (insert first (PHP 5 4)) 3 (↑a2147483656 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483656 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483656 a2147483658 (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483656 a2147483658 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483656 a2147483656 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483656 a2147483688 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483656 a2147483784 ((0,3),false) (by decide +kernel) (by decide +kernel) r335)
  · exact Or.inl (branch_weaken a2147483656 a2147484168 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147485698 a2147484168 (by decide +kernel) (by decide +kernel) r475))
  · exact Or.inl (branch_weaken a2147483656 a2147485704 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485704 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2147483656 a2147491848 ((1,2),false) (by decide +kernel) (by decide +kernel) r473)
  · exact Or.inl (branch_weaken a2147483656 a2147516424 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516424 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483656 a2147614728 ((2,0),false) (by decide +kernel) (by decide +kernel) r425)
  · exact Or.inl (branch_weaken a2147483656 a2148007944 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2147483656 a2149580808 ((2,2),false) (by decide +kernel) (by decide +kernel) r421)
  · exact Or.inl (branch_weaken a2147483656 a2155872264 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483656 a2181038088 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2147483656 a2281701384 ((3,1),false) (by decide +kernel) (by decide +kernel) r342)
  · exact Or.inl (branch_weaken a2147483656 a2684354568 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354568 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2147483656 a2147483656 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483656 a10737418248 ((4,0),false) (by decide +kernel) (by decide +kernel) r339)
  · exact Or.inl (branch_weaken a2147483656 a36507222024 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222024 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2147483656 a139586437128 ((4,2),false) (by decide +kernel) (by decide +kernel) r337)
  · exact Or.inl (branch_weaken a2147483656 a551903297544 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r485))

def a2147483650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false)}

def a2147484162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false)}

def a2147516418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,3),false)}

theorem r595 : RobS (insert first (PHP 5 4)) 3 (↑a2147483650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483650 a2147483658 (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483650 a2147483650 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483650 a2147483658 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483650 a2147483682 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483650 a2147483778 ((0,3),false) (by decide +kernel) (by decide +kernel) r336)
  · exact Or.inl (branch_weaken a2147483650 a2147484162 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484162 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147483650 a2147485698 ((1,1),false) (by decide +kernel) (by decide +kernel) r475)
  · exact Or.inl (branch_weaken a2147483650 a2147491842 ((1,2),false) (by decide +kernel) (by decide +kernel) r474)
  · exact Or.inl (branch_weaken a2147483650 a2147516418 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516418 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483650 a2147614722 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147483650 a2148007938 ((2,1),false) (by decide +kernel) (by decide +kernel) r428)
  · exact Or.inl (branch_weaken a2147483650 a2149580802 ((2,2),false) (by decide +kernel) (by decide +kernel) r427)
  · exact Or.inl (branch_weaken a2147483650 a2155872258 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2147483650 a2181038082 ((3,0),false) (by decide +kernel) (by decide +kernel) r351)
  · exact Or.inl (branch_weaken a2147483650 a2281701378 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147483650 a2684354562 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354562 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147483650 a2147483650 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483650 a10737418242 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147483650 a36507222018 ((4,1),false) (by decide +kernel) (by decide +kernel) r340)
  · exact Or.inl (branch_weaken a2147483650 a139586437122 ((4,2),false) (by decide +kernel) (by decide +kernel) r338)
  · exact Or.inl (branch_weaken a2147483650 a551903297538 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r485))

def a536870944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false)}

def a536871456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,2),false)}

def a536872992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,2),false)}

def a536879136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,2),false)}

def a536903712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,2),false)}

theorem r596 : RobS (insert first (PHP 5 4)) 3 (↑a536870944 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536870944 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870944 a536870946 (by decide +kernel) r366)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870944 a536870946 ((0,0),false) (by decide +kernel) (by decide +kernel) r366)
  · exact Or.inl (branch_weaken a536870944 a536870952 ((0,1),false) (by decide +kernel) (by decide +kernel) r365)
  · exact Or.inl (branch_weaken a536870944 a536870944 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870944 a536871072 ((0,3),false) (by decide +kernel) (by decide +kernel) r362)
  · exact Or.inl (branch_weaken a536870944 a536871456 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871456 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a536870944 a536872992 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872992 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a536870944 a536879136 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879136 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a536870944 a536903712 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903712 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a536870944 a537002016 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002016 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a536870944 a537395232 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395232 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a536870944 a538968096 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968096 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a536870944 a545259552 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259552 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a536870944 a570425376 ((3,0),false) (by decide +kernel) (by decide +kernel) r345)
  · exact Or.inl (branch_weaken a536870944 a671088672 ((3,1),false) (by decide +kernel) (by decide +kernel) r343)
  · exact Or.inl (branch_weaken a536870944 a536870944 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870944 a2684354592 ((3,3),false) (by decide +kernel) (by decide +kernel) r341)
  · exact Or.inl (branch_weaken a536870944 a9126805536 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805536 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870944 a34896609312 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609312 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870944 a137975824416 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824416 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a536870944 a550292684832 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684832 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a134217736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false)}

def a134218248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false)}

def a134219784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false)}

def a134225928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false)}

def a134250504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false)}

theorem r597 : RobS (insert first (PHP 5 4)) 3 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217736 a134217738 (by decide +kernel) r368)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217736 a134217738 ((0,0),false) (by decide +kernel) (by decide +kernel) r368)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a134217768 ((0,2),false) (by decide +kernel) (by decide +kernel) r367)
  · exact Or.inl (branch_weaken a134217736 a134217864 ((0,3),false) (by decide +kernel) (by decide +kernel) r363)
  · exact Or.inl (branch_weaken a134217736 a134218248 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218248 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134217736 a134219784 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134217736 a134225928 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134217736 a134250504 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250504 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134217736 a134348808 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134217736 a134742024 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134217736 a136314888 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134217736 a142606344 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134217736 a167772168 ((3,0),false) (by decide +kernel) (by decide +kernel) r346)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a671088648 ((3,2),false) (by decide +kernel) (by decide +kernel) r344)
  · exact Or.inl (branch_weaken a134217736 a2281701384 ((3,3),false) (by decide +kernel) (by decide +kernel) r342)
  · exact Or.inl (branch_weaken a134217736 a8724152328 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a34493956104 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956104 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134217736 a137573171208 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a549890031624 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a134217760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false)}

def a134218272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,1),false)}

def a134219808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,1),false)}

def a134225952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,1),false)}

theorem r598 : RobS (insert first (PHP 5 4)) 3 (↑a134217760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217760 a134217762 (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217760 a134217762 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217760 a134217768 ((0,1),false) (by decide +kernel) (by decide +kernel) r367)
  · exact Or.inl (branch_weaken a134217760 a134217760 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217760 a134217888 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217888 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217760 a134218272 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134225922 a134218272 (by decide +kernel) (by decide +kernel) r477))
  · exact Or.inl (branch_weaken a134217760 a134219808 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219808 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217760 a134225952 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225952 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a134250528 ((1,3),false) (by decide +kernel) (by decide +kernel) r452)
  · exact Or.inl (branch_weaken a134217760 a134348832 ((2,0),false) (by decide +kernel) (by decide +kernel) r424)
  · exact Or.inl (branch_weaken a134217760 a134742048 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742048 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217760 a136314912 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314912 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a142606368 ((2,3),false) (by decide +kernel) (by decide +kernel) r399)
  · exact Or.inl (branch_weaken a134217760 a167772192 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a134217760 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217760 a671088672 ((3,2),false) (by decide +kernel) (by decide +kernel) r343)
  · exact Or.inl (branch_weaken a134217760 a2281701408 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701408 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a8724152352 ((4,0),false) (by decide +kernel) (by decide +kernel) r352)
  · exact Or.inl (branch_weaken a134217760 a34493956128 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956128 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217760 a137573171232 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a549890031648 ((4,3),false) (by decide +kernel) (by decide +kernel) r347)

def a536870920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false)}

def a536871432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false)}

def a536872968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false)}

def a536879112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false)}

theorem r599 : RobS (insert first (PHP 5 4)) 3 (↑a536870920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536870920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870920 a536870922 (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870920 a536870922 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870920 a536870920 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870920 a536870952 ((0,2),false) (by decide +kernel) (by decide +kernel) r365)
  · exact Or.inl (branch_weaken a536870920 a536871048 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871048 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870920 a536871432 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536872962 a536871432 (by decide +kernel) (by decide +kernel) r478))
  · exact Or.inl (branch_weaken a536870920 a536872968 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872968 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a536870920 a536879112 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879112 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870920 a536903688 ((1,3),false) (by decide +kernel) (by decide +kernel) r453)
  · exact Or.inl (branch_weaken a536870920 a537001992 ((2,0),false) (by decide +kernel) (by decide +kernel) r426)
  · exact Or.inl (branch_weaken a536870920 a537395208 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395208 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a536870920 a538968072 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968072 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870920 a545259528 ((2,3),false) (by decide +kernel) (by decide +kernel) r400)
  · exact Or.inl (branch_weaken a536870920 a570425352 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425352 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a536870920 a671088648 ((3,1),false) (by decide +kernel) (by decide +kernel) r344)
  · exact Or.inl (branch_weaken a536870920 a536870920 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870920 a2684354568 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354568 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a536870920 a9126805512 ((4,0),false) (by decide +kernel) (by decide +kernel) r355)
  · exact Or.inl (branch_weaken a536870920 a34896609288 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609288 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a536870920 a137975824392 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824392 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870920 a550292684808 ((4,3),false) (by decide +kernel) (by decide +kernel) r348)

def a33554464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false)}

def a33554976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,0),false)}

def a33556512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,0),false)}

def a33562656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,0),false)}

theorem r600 : RobS (insert first (PHP 5 4)) 3 (↑a33554464 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554464 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554464 a33554466 (by decide +kernel) r369)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554464 a33554466 ((0,0),false) (by decide +kernel) (by decide +kernel) r369)
  · exact Or.inl (branch_weaken a33554464 a33554472 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554464 a33554464 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554464 a33554592 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554592 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554464 a33554976 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554976 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554464 a33556512 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33562632 a33556512 (by decide +kernel) (by decide +kernel) r476))
  · exact Or.inl (branch_weaken a33554464 a33562656 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562656 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a33587232 ((1,3),false) (by decide +kernel) (by decide +kernel) r454)
  · exact Or.inl (branch_weaken a33554464 a33685536 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685536 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554464 a34078752 ((2,1),false) (by decide +kernel) (by decide +kernel) r422)
  · exact Or.inl (branch_weaken a33554464 a35651616 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651616 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a41943072 ((2,3),false) (by decide +kernel) (by decide +kernel) r401)
  · exact Or.inl (branch_weaken a33554464 a33554464 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554464 a167772192 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a570425376 ((3,2),false) (by decide +kernel) (by decide +kernel) r345)
  · exact Or.inl (branch_weaken a33554464 a2181038112 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038112 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a8623489056 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489056 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554464 a34393292832 ((4,1),false) (by decide +kernel) (by decide +kernel) r353)
  · exact Or.inl (branch_weaken a33554464 a137472507936 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507936 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a549789368352 ((4,3),false) (by decide +kernel) (by decide +kernel) r349)

def a33554440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false)}

def a33554952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false)}

def a33556488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false)}

theorem r601 : RobS (insert first (PHP 5 4)) 3 (↑a33554440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554440 a33554442 (by decide +kernel) r370)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554440 a33554442 ((0,0),false) (by decide +kernel) (by decide +kernel) r370)
  · exact Or.inl (branch_weaken a33554440 a33554440 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554440 a33554472 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554440 a33554568 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554440 a33554952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554952 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554440 a33556488 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a33554440 a33562632 ((1,2),false) (by decide +kernel) (by decide +kernel) r476)
  · exact Or.inl (branch_weaken a33554440 a33587208 ((1,3),false) (by decide +kernel) (by decide +kernel) r455)
  · exact Or.inl (branch_weaken a33554440 a33685512 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554440 a34078728 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a33554440 a35651592 ((2,2),false) (by decide +kernel) (by decide +kernel) r423)
  · exact Or.inl (branch_weaken a33554440 a41943048 ((2,3),false) (by decide +kernel) (by decide +kernel) r402)
  · exact Or.inl (branch_weaken a33554440 a33554440 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554440 a167772168 ((3,1),false) (by decide +kernel) (by decide +kernel) r346)
  · exact Or.inl (branch_weaken a33554440 a570425352 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425352 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a33554440 a2181038088 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a33554440 a8623489032 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554440 a34393292808 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292808 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a33554440 a137472507912 ((4,2),false) (by decide +kernel) (by decide +kernel) r357)
  · exact Or.inl (branch_weaken a33554440 a549789368328 ((4,3),false) (by decide +kernel) (by decide +kernel) r350)

def a33554434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false)}

def a33554946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false)}

def a33556482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false)}

def a33562626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false)}

def a33587202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false)}

theorem r602 : RobS (insert first (PHP 5 4)) 3 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554434 a33554442 (by decide +kernel) r370)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554434 a33554434 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a33554442 ((0,1),false) (by decide +kernel) (by decide +kernel) r370)
  · exact Or.inl (branch_weaken a33554434 a33554466 ((0,2),false) (by decide +kernel) (by decide +kernel) r369)
  · exact Or.inl (branch_weaken a33554434 a33554562 ((0,3),false) (by decide +kernel) (by decide +kernel) r364)
  · exact Or.inl (branch_weaken a33554434 a33554946 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a33554434 a33556482 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33554434 a33562626 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562626 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33554434 a33587202 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33554434 a33685506 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33554434 a34078722 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a33554434 a35651586 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a33554434 a41943042 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a33554434 a33554434 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a167772162 ((3,1),false) (by decide +kernel) (by decide +kernel) r359)
  · exact Or.inl (branch_weaken a33554434 a570425346 ((3,2),false) (by decide +kernel) (by decide +kernel) r358)
  · exact Or.inl (branch_weaken a33554434 a2181038082 ((3,3),false) (by decide +kernel) (by decide +kernel) r351)
  · exact Or.inl (branch_weaken a33554434 a8623489026 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33554434 a34393292802 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a33554434 a137472507906 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a33554434 a549789368322 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) r479))

def a536870914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false)}

def a536871426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false)}

def a536879106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,2),false)}

theorem r603 : RobS (insert first (PHP 5 4)) 3 (↑a536870914 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536870914 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870914 a536870922 (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870914 a536870914 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870914 a536870922 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870914 a536870946 ((0,2),false) (by decide +kernel) (by decide +kernel) r366)
  · exact Or.inl (branch_weaken a536870914 a536871042 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870914 a536871426 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871426 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a536870914 a536872962 ((1,1),false) (by decide +kernel) (by decide +kernel) r478)
  · exact Or.inl (branch_weaken a536870914 a536879106 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879106 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870914 a536903682 ((1,3),false) (by decide +kernel) (by decide +kernel) r456)
  · exact Or.inl (branch_weaken a536870914 a537001986 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001986 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a536870914 a537395202 ((2,1),false) (by decide +kernel) (by decide +kernel) r430)
  · exact Or.inl (branch_weaken a536870914 a538968066 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968066 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870914 a545259522 ((2,3),false) (by decide +kernel) (by decide +kernel) r403)
  · exact Or.inl (branch_weaken a536870914 a570425346 ((3,0),false) (by decide +kernel) (by decide +kernel) r358)
  · exact Or.inl (branch_weaken a536870914 a671088642 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a536870914 a536870914 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870914 a2684354562 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354562 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a536870914 a9126805506 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805506 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a536870914 a34896609282 ((4,1),false) (by decide +kernel) (by decide +kernel) r356)
  · exact Or.inl (branch_weaken a536870914 a137975824386 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824386 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536870914 a550292684802 ((4,3),false) (by decide +kernel) (by decide +kernel) r354)

def a134217730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false)}

def a134218242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false)}

def a134219778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false)}

theorem r604 : RobS (insert first (PHP 5 4)) 3 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217730 a134217738 (by decide +kernel) r368)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217730 a134217730 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a134217738 ((0,1),false) (by decide +kernel) (by decide +kernel) r368)
  · exact Or.inl (branch_weaken a134217730 a134217762 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217730 a134217858 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217730 a134218242 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134217730 a134219778 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217730 a134225922 ((1,2),false) (by decide +kernel) (by decide +kernel) r477)
  · exact Or.inl (branch_weaken a134217730 a134250498 ((1,3),false) (by decide +kernel) (by decide +kernel) r457)
  · exact Or.inl (branch_weaken a134217730 a134348802 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134217730 a134742018 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217730 a136314882 ((2,2),false) (by decide +kernel) (by decide +kernel) r429)
  · exact Or.inl (branch_weaken a134217730 a142606338 ((2,3),false) (by decide +kernel) (by decide +kernel) r404)
  · exact Or.inl (branch_weaken a134217730 a167772162 ((3,0),false) (by decide +kernel) (by decide +kernel) r359)
  · exact Or.inl (branch_weaken a134217730 a134217730 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a671088642 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134217730 a2281701378 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134217730 a8724152322 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134217730 a34493956098 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217730 a137573171202 ((4,2),false) (by decide +kernel) (by decide +kernel) r361)
  · exact Or.inl (branch_weaken a134217730 a549890031618 ((4,3),false) (by decide +kernel) (by decide +kernel) r360)

def a8388736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false)}

def a8389248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,3),false)}

def a8390784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,3),false)}

def a8396928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,3),false)}

def a8421504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false)}

theorem r605 : RobS (insert first (PHP 5 4)) 3 (↑a8388736 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388736 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388736 a8388738 (by decide +kernel) r433)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388736 a8388738 ((0,0),false) (by decide +kernel) (by decide +kernel) r433)
  · exact Or.inl (branch_weaken a8388736 a8388744 ((0,1),false) (by decide +kernel) (by decide +kernel) r432)
  · exact Or.inl (branch_weaken a8388736 a8388768 ((0,2),false) (by decide +kernel) (by decide +kernel) r431)
  · exact Or.inl (branch_weaken a8388736 a8388736 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388736 a8389248 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389248 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a8388736 a8390784 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390784 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a8388736 a8396928 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396928 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a8388736 a8421504 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421504 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a8519808 ((2,0),false) (by decide +kernel) (by decide +kernel) r379)
  · exact Or.inl (branch_weaken a8388736 a8913024 ((2,1),false) (by decide +kernel) (by decide +kernel) r377)
  · exact Or.inl (branch_weaken a8388736 a10485888 ((2,2),false) (by decide +kernel) (by decide +kernel) r373)
  · exact Or.inl (branch_weaken a8388736 a8388736 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388736 a41943168 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a142606464 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a545259648 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259648 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a2155872384 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a8388736 a8598323328 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a34368127104 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127104 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a137447342208 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342208 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a549764202624 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))

def a2097184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false)}

def a2097696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,2),false)}

def a2099232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,2),false)}

def a2105376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false)}

def a2129952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false)}

theorem r606 : RobS (insert first (PHP 5 4)) 3 (↑a2097184 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097184 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097184 a2097186 (by decide +kernel) r436)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097184 a2097186 ((0,0),false) (by decide +kernel) (by decide +kernel) r436)
  · exact Or.inl (branch_weaken a2097184 a2097192 ((0,1),false) (by decide +kernel) (by decide +kernel) r435)
  · exact Or.inl (branch_weaken a2097184 a2097184 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097184 a2097312 ((0,3),false) (by decide +kernel) (by decide +kernel) r434)
  · exact Or.inl (branch_weaken a2097184 a2097696 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097696 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a2097184 a2099232 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099232 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a2097184 a2105376 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105376 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a2129952 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129952 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a2097184 a2228256 ((2,0),false) (by decide +kernel) (by decide +kernel) r380)
  · exact Or.inl (branch_weaken a2097184 a2621472 ((2,1),false) (by decide +kernel) (by decide +kernel) r378)
  · exact Or.inl (branch_weaken a2097184 a2097184 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097184 a10485792 ((2,3),false) (by decide +kernel) (by decide +kernel) r376)
  · exact Or.inl (branch_weaken a2097184 a35651616 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651616 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a136314912 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314912 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a538968096 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968096 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a2097184 a2149580832 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580832 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a8592031776 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031776 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a34361835552 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835552 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a137441050656 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050656 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a2097184 a549757911072 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911072 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2097280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false)}

def a2097792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false)}

def a2099328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false)}

def a2105472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false)}

def a2130048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false)}

theorem r607 : RobS (insert first (PHP 5 4)) 3 (↑a2097280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097280 a2097282 (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097280 a2097282 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097280 a2097288 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097280 a2097312 ((0,2),false) (by decide +kernel) (by decide +kernel) r434)
  · exact Or.inl (branch_weaken a2097280 a2097280 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097280 a2097792 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2129922 a2097792 (by decide +kernel) (by decide +kernel) r489))
  · exact Or.inl (branch_weaken a2097280 a2099328 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2129928 a2099328 (by decide +kernel) (by decide +kernel) r488))
  · exact Or.inl (branch_weaken a2097280 a2105472 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105472 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097280 a2130048 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130048 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097280 a2228352 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228352 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097280 a2621568 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097280 a2097280 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097280 a10485888 ((2,3),false) (by decide +kernel) (by decide +kernel) r373)
  · exact Or.inl (branch_weaken a2097280 a35651712 ((3,0),false) (by decide +kernel) (by decide +kernel) r391)
  · exact Or.inl (branch_weaken a2097280 a136315008 ((3,1),false) (by decide +kernel) (by decide +kernel) r389)
  · exact Or.inl (branch_weaken a2097280 a538968192 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968192 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097280 a2149580928 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580928 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097280 a8592031872 ((4,0),false) (by decide +kernel) (by decide +kernel) r372)
  · exact Or.inl (branch_weaken a2097280 a34361835648 ((4,1),false) (by decide +kernel) (by decide +kernel) r371)
  · exact Or.inl (branch_weaken a2097280 a137441050752 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050752 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a2097280 a549757911168 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911168 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r607

end RUPResearch.KernelDominance6
