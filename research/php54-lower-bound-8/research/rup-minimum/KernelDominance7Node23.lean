import KernelDominance7Node22

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2147491848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false)}

def a2147491850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,3),false)}

def a2147492360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,3),false)}

def a2147493896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,3),false)}

def a2147524616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,3),false)}

def a2148016136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,3),false)}

def a2155880456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,3),false)}

def a2181046280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false)}

def a2684362760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((3,3),false)}

def a36507230216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,1),false)}

theorem r368 : RobS (insert first (PHP 5 4)) 2 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147491848 a2147491850 (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) r137))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147491848 a2147491850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147491880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491880 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a2147491848 a2147491976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491976 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2147491848 a2147492360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492360 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2147491848 a2147493896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493896 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147524616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147524616 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a2147491848 a2147622920 ((2,0),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a2147491848 a2148016136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148016136 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2149589000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147491848 a2155880456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880456 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2147491848 a2181046280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2281709576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2684362760 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362760 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a10737426440 ((4,0),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a2147491848 a36507230216 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507230216) (by decide +kernel) (transport p5_04132 p4_1230 a537395714 a36507230216 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147491848 a139586445320 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445320 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147491848 a551903305736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305736 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))

def a2147491842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false)}

def a2147492354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((3,3),false)}

def a2147493890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,3),false)}

def a2147524610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,3),false)}

def a2147622914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((3,3),false)}

def a2155880450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,3),false)}

def a2281709570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((3,3),false)}

def a2684362754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,2),false),((3,3),false)}

def a10737426434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,0),false)}

def a36507230210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,1),false)}

theorem r369 : RobS (insert first (PHP 5 4)) 2 (↑a2147491842 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147491842 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147491842 a2147491850 (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) r137))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147491842 a2147491842 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491842 a2147491850 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a2147491842 a2147491874 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491874 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a2147491842 a2147491970 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491970 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147491842 a2147492354 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492354 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147491842 a2147493890 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493890 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147491842 a2147491842 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491842 a2147524610 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147524610 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a2147491842 a2147622914 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147622914 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2147491842 a2148016130 ((2,1),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a2147491842 a2149588994 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149588994 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147491842 a2155880450 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880450 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147491842 a2181046274 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046274 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491842 a2281709570 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709570 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491842 a2684362754 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362754 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147491842 a2147491842 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491842 a10737426434 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737426434 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2147491842 a36507230210 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507230210) (by decide +kernel) (transport p5_04132 p4_0123 a2149582850 a36507230210 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a2147491842 a139586445314 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445314 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147491842 a551903305730 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305730 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))

def a2147485698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false)}

def a2147485730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,3),false)}

def a2147486210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,3),false)}

def a2147518466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,3),false)}

def a2147616770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,3),false)}

def a2155874306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,3),false)}

def a2281703426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,3),false)}

def a2684356610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false)}

def a10737420290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,0),false)}

def a36507224066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,1),false)}

theorem r370 : RobS (insert first (PHP 5 4)) 2 (↑a2147485698 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147485698 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147485698 a2147485706 (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) r138))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147485698 a2147485698 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147485698 a2147485706 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2147485698 a2147485730 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485730 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2147485698 a2147485826 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485826 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147485698 a2147486210 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147486210 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147485698 a2147485698 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147485698 a2147493890 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493890 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147485698 a2147518466 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147518466 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2147485698 a2147616770 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147616770 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2147485698 a2148009986 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009986 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147485698 a2149582850 ((2,2),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a2147485698 a2155874306 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155874306 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147485698 a2181040130 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040130 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147485698 a2281703426 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703426 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147485698 a2684356610 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356610 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147485698 a2147485698 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147485698 a10737420290 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737420290 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2147485698 a36507224066 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507224066) (by decide +kernel) (transport p5_14032 p4_1032 a537395714 a36507224066 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147485698 a139586439170 ((4,2),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a2147485698 a551903299586 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903299586 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))

def a33562632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false)}

def a33562760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false)}

def a33563144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false)}

def a33564680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false)}

def a33693704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false)}

def a34086920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false)}

def a570433544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false)}

def a34393301000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false)}

theorem r371 : RobS (insert first (PHP 5 4)) 2 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33562632 a33562634 (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33562632 a33562634 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33562664 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562664 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a33562632 a33562760 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562760 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33562632 a33563144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33563144 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33564680 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33564680 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33595400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33693704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a33562632 a34086920 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086920 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a35659784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33562632 a41951240 ((2,3),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a33562632 a33562632 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a167780360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a570433544 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433544 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33562632 a2181046280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a8623497224 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a33562632 a34393301000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393301000) (by decide +kernel) (transport p5_04312 p4_1023 a537395714 a34393301000 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33562632 a137472516104 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516104 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33562632 a549789376520 ((4,3),false) (by decide +kernel) (by decide +kernel) r56)

def a536872962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false)}

def a536873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,2),false)}

def a536873474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,2),false)}

def a536881154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,2),false)}

def a537004034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,2),false)}

def a538970114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false)}

def a671090690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,2),false)}

def a9126807554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,0),false)}

def a34896611330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,1),false)}

theorem r372 : RobS (insert first (PHP 5 4)) 2 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536872962 a536872970 (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) r141))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536872962 a536872962 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536872970 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a536872962 a536872994 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872994 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536872962 a536873090 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873090 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a536872962 a536873474 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873474 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536881154 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536881154 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a536872962 a536905730 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905730 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536872962 a537004034 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537004034 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a536872962 a537397250 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397250 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a538970114 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536872962 a545261570 ((2,3),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a536872962 a570427394 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427394 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a671090690 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090690 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a2684356610 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356610 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a9126807554 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807554 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a536872962 a34896611330 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896611330) (by decide +kernel) (transport p5_14032 p4_1023 a537395714 a34896611330 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536872962 a137975826434 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975826434 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536872962 a550292686850 ((4,3),false) (by decide +kernel) (by decide +kernel) r57)

def a134225922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false)}

def a134226050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,1),false)}

def a134226434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((3,1),false)}

def a134227970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,1),false)}

def a134356994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((3,1),false)}

def a134750210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,1),false)}

def a671096834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((3,2),false)}

def a8724160514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,0),false)}

def a34493964290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,1),false)}

theorem r373 : RobS (insert first (PHP 5 4)) 2 (↑a134225922 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134225922 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134225922 a134225930 (by decide +kernel) (cube_mono a134225930 a138112147610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134225922 a134225922 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134225922 a134225930 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225930 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134225922 a134225954 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225954 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a134226050 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226050 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134225922 a134226434 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226434 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a134227970 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134227970 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a134225922 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134225922 a134258690 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134258690 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a134356994 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134356994 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a134225922 a134750210 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134750210 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a136323074 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136323074 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134225922 a142614530 ((2,3),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a134225922 a167780354 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780354 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a134225922 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134225922 a671096834 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671096834 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134225922 a2281709570 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709570 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a8724160514 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724160514 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a134225922 a34493964290 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493964290) (by decide +kernel) (transport p5_34012 p4_1023 a537395714 a34493964290 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a134225922 a137573179394 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179394 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134225922 a549890039810 ((4,3),false) (by decide +kernel) (by decide +kernel) r58)

def a2129928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false)}

def a2129930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false)}

def a2130440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,2),false)}

def a2131976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,2),false)}

def a2138120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,2),false)}

def a2261000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false)}

def a10518536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((2,3),false)}

def a136347656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,1),false)}

def a34361868296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,1),false)}

theorem r374 : RobS (insert first (PHP 5 4)) 2 (↑a2129928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2129928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2129928 a2129930 (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2129928 a2129930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a2129960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129960 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2129928 a2130056 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130056 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a2129928 a2130440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130440 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2129928 a2131976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131976 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2129928 a2138120 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2138120 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a2261000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261000 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2654216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654216 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a10518536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518536 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2129928 a35684360 ((3,0),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a2129928 a136347656 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136347656 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a539000840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000840 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2129928 a2149613576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613576 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2129928 a8592064520 ((4,0),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a2129928 a34361868296 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361868296) (by decide +kernel) (transport p5_04213 p4_1230 a537395714 a34361868296 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2129928 a137441083400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083400 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2129928 a549757943816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943816 a551913816170 (by decide +kernel) r121))

def a8396808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false)}

def a8397320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,3),false)}

def a8398856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,3),false)}

def a8429576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,3),false)}

def a8527880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false)}

def a10493960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((2,3),false)}

def a142614536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,1),false)}

def a34368135176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,1),false)}

theorem r375 : RobS (insert first (PHP 5 4)) 2 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8396808 a8396810 (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) r137))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8396808 a8396810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8396840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396840 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8396808 a8396936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396936 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a8396808 a8397320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8397320 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a8396808 a8398856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398856 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8429576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8429576 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8396808 a8527880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527880 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a8396808 a8921096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921096 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a10493960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10493960 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a41951240 ((3,0),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a8396808 a142614536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142614536 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8396808 a545267720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267720 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8396808 a2155880456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880456 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a8396808 a8598331400 ((4,0),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a8396808 a34368135176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368135176) (by decide +kernel) (transport p5_04123 p4_1230 a537395714 a34368135176 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8396808 a137447350280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350280 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8396808 a549764210696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210696 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))

def a163848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false)}

def a163880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false)}

def a164360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,0),false)}

def a165896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false)}

def a172040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false)}

def a8552456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,3),false)}

def a134381576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,1),false)}

def a34359902216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,1),false)}

theorem r376 : RobS (insert first (PHP 5 4)) 2 (↑a163848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a163848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a163848 a163850 (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r127))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a163848 a163850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a163848 a163848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a163880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a163880 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a163848 a163976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163976 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a163848 a164360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a164360 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a165896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a165896 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a163848 a172040 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172040 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a163848 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a163848 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a688136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a688136 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a2261000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261000 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a8552456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552456 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a163848 a33718280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718280 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a163848 a134381576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381576 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a537034760 ((3,2),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a163848 a2147647496 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647496 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a163848 a8590098440 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098440 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a163848 a34359902216 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359902216) (by decide +kernel) (transport p5_04213 p4_1032 a537395714 a34359902216 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a163848 a137439117320 ((4,2),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a163848 a549755977736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977736 a551911850090 (by decide +kernel) r127))

def a139272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false)}

def a139400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,0),false)}

def a139784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,0),false)}

def a141320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false)}

def a2236424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,2),false)}

def a134357000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,1),false)}

def a34359877640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,1),false)}

theorem r377 : RobS (insert first (PHP 5 4)) 2 (↑a139272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139272 a139274 (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) r128))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139272 a139274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a139272 a139272 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a139304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139304 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a139272 a139400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139400 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a139272 a139784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139784 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a141320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a141320 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a139272 a139272 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a172040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a172040 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a139272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a663560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a663560 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a2236424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2236424 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a139272 a8527880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527880 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a139272 a33693704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a139272 a134357000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134357000 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a537010184 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537010184 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a139272 a2147622920 ((3,3),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a139272 a8590073864 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073864 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a139272 a34359877640 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359877640) (by decide +kernel) (transport p5_04213 p4_1023 a537395714 a34359877640 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a139272 a137439092744 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092744 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a139272 a549755953160 ((4,3),false) (by decide +kernel) (by decide +kernel) r101)

def a8390658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false)}

def a8390690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false)}

def a8391170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false)}

def a8398850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false)}

def a8423426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false)}

def a8914946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false)}

def a10487810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false)}

def a41945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false)}

def a8598325250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false)}

def a34368129026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false)}

theorem r378 : RobS (insert first (PHP 5 4)) 2 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8390658 a8390666 (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r138))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8390658 a8390658 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8390666 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a8390658 a8390690 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390690 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a8390658 a8390786 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390786 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8390658 a8391170 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8391170 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8398850 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398850 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8390658 a8423426 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8423426 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a8390658 a8521730 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521730 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8914946 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8914946 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a10487810 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a41945090 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41945090 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a8390658 a142608386 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608386 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a545261570 ((3,2),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a8390658 a2155874306 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155874306 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8390658 a8598325250 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598325250 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a8390658 a34368129026 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368129026) (by decide +kernel) (transport p5_14023 p4_1032 a537395714 a34368129026 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8390658 a137447344130 ((4,2),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a8390658 a549764204546 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))

def a2099202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false)}

def a2099330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false)}

def a2099714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false)}

def a2107394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false)}

def a2131970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false)}

def a2623490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false)}

def a35653634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false)}

def a8592033794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false)}

def a34361837570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false)}

theorem r379 : RobS (insert first (PHP 5 4)) 2 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099202 a2099210 (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) r141))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099202 a2099202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2099202 a2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2099202 a2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099330 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2099202 a2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099714 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2107394 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2099202 a2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2099202 a2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623490 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653634 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a2099202 a136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2099202 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a2099202 a8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033794 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a2099202 a34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361837570) (by decide +kernel) (transport p5_14023 p4_1023 a537395714 a34361837570 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2099202 a137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2099202 a549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) r135)

def a557088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false)}

def a557090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false)}

def a557600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,1),false)}

def a559136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,1),false)}

def a565280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,1),false)}

def a688160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,1),false)}

def a8945696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,3),false)}

def a537428000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,2),false)}

def a34360295456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,1),false)}

def a137439510560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,2),false)}

theorem r380 : RobS (insert first (PHP 5 4)) 2 (↑a557088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a557088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a557088 a557090 (by decide +kernel) (cube_mono a557090 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a557088 a557090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a557090 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a557088 a557096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557096 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a557088 a557088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557088 a557216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557216 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557088 a557600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a557600 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a557088 a559136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a559136 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a557088 a565280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a565280 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557088 a557088 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557088 a688160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a688160 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557088 a557088 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557088 a2654240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654240 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a557088 a8945696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945696 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a557088 a34111520 ((3,0),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a557088 a134774816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774816 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557088 a537428000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537428000 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a557088 a2148040736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040736 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a557088 a8590491680 ((4,0),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a557088 a34360295456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360295456) (by decide +kernel) (transport p5_24013 p4_1230 a537395714 a34360295456 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a557088 a137439510560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439510560 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a557088 a549756370976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370976 a551912243306 (by decide +kernel) r124))

def a557058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false)}

def a557570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,1),false)}

def a559106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,1),false)}

def a565250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false)}

def a2654210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false)}

def a8945666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,3),false)}

def a34111490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,0),false)}

def a8590491650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,0),false)}

def a34360295426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,1),false)}

theorem r381 : RobS (insert first (PHP 5 4)) 2 (↑a557058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a557058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a557058 a557066 (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a557058 a557058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a557066 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a557058 a557090 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a557090 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a557058 a557186 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557186 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a557570 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a557570 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a559106 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a559106 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a565250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a565250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a557058 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a688130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a688130 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a557058 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a2654210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654210 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a8945666 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945666 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a557058 a34111490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111490 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a557058 a134774786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774786 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a537427970 ((3,2),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a557058 a2148040706 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040706 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a557058 a8590491650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491650 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a557058 a34360295426 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360295426) (by decide +kernel) (transport p5_24013 p4_1032 a537395714 a34360295426 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a557058 a137439510530 ((4,2),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a557058 a549756370946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370946 a551912243306 (by decide +kernel) r124))

def a532482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false)}

def a532610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,1),false)}

def a532994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,1),false)}

def a534530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,1),false)}

def a2629634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,2),false)}

def a8921090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,3),false)}

def a34086914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,0),false)}

def a8590467074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,0),false)}

def a34360270850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,1),false)}

theorem r382 : RobS (insert first (PHP 5 4)) 2 (↑a532482 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a532482 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a532482 a532490 (by decide +kernel) (cube_mono a532490 a137978454170 (by decide +kernel) r125))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a532482 a532482 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a532482 a532490 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532490 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a532482 a532514 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532514 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a532482 a532610 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a532610 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a532482 a532994 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a532994 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a532482 a534530 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a534530 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a532482 a532482 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a532482 a565250 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a565250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a532482 a663554 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a663554 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a532482 a532482 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a532482 a2629634 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2629634 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a532482 a8921090 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921090 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a532482 a34086914 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086914 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a532482 a134750210 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134750210 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a532482 a537403394 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537403394 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a532482 a2148016130 ((3,3),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a532482 a8590467074 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590467074 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a532482 a34360270850 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360270850) (by decide +kernel) (transport p5_24013 p4_1023 a537395714 a34360270850 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a532482 a137439485954 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439485954 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a532482 a549756346370 ((4,3),false) (by decide +kernel) (by decide +kernel) r103)

def a163872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false)}

def a164384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,0),false)}

def a165920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,0),false)}

def a172064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false)}

def a8552480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,3),false)}

def a537034784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,2),false)}

def a34359902240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,1),false)}

def a137439117344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,2),false)}

theorem r383 : RobS (insert first (PHP 5 4)) 2 (↑a163872 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a163872 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a163872 a163874 (by decide +kernel) (cube_mono a163874 a551911850090 (by decide +kernel) r127))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a163872 a163874 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163874 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a163872 a163880 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a163880 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a163872 a163872 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163872 a164000 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a164000 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a163872 a164384 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a164384 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a163872 a165920 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a165920 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a163872 a172064 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172064 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a163872 a163872 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163872 a163872 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163872 a688160 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a688160 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163872 a2261024 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261024 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a163872 a8552480 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552480 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a163872 a33718304 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718304 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a163872 a134381600 ((3,1),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a163872 a537034784 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537034784 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a163872 a2147647520 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647520 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a163872 a8590098464 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098464 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a163872 a34359902240 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359902240) (by decide +kernel) (transport p5_24013 p4_0123 a2149582850 a34359902240 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a163872 a137439117344 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439117344 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a163872 a549755977760 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977760 a551911850090 (by decide +kernel) r127))

#print axioms r383

end RUPResearch.KernelDominance7
