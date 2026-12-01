import KernelDominance7Node17

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a524298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false)}

def a526346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false)}

def a532490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,1),false)}

def a557066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,1),false)}

def a537395210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,2),false)}

def a2148007946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,3),false)}

def a34360262666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,1),false)}

def a137439477770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,2),false)}

def a549756338186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,3),false)}

theorem r288 : RobS (insert first (PHP 5 4)) 2 (↑a524298 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524298 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524298 a551912243306 (by decide +kernel) r124)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524298 a524298 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a524298 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a551912243306 ((0,2),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a524298 a137978454170 ((0,3),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a524298 a524810 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a526346 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a532490 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532490 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a524298 a557066 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a524298 a655370 ((2,0),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a524298 a524298 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a2621450 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a524298 a8912906 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912906 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a524298 a34078730 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a134742026 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742026 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a537395210 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395210 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a524298 a2148007946 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a524298 a8590458890 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a524298 a34360262666 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360262666) (by decide +kernel) (transport p5_02413 p4_1023 a131594 a34360262666 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a524298 a137439477770 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a524298 a549756338186 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r124))

def a2148007968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false)}

def a2148007970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,3),false)}

def a2148008480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((3,3),false)}

def a2148010016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((3,3),false)}

def a2148016160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((3,3),false)}

def a2148040736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,3),false)}

def a2148139040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,3),false)}

def a2150105120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,3),false)}

def a2181562400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,3),false)}

def a36507746336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,1),false)}

def a551903821856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,3),false)}

theorem r289 : RobS (insert first (PHP 5 4)) 2 (↑a2148007968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2148007968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007968 a2148007970 (by decide +kernel) (cube_mono a2148007970 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007968 a2148007970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007970 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2148007968 a2148007976 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007976 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2148007968 a2148007968 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007968 a2148008096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008096 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007968 a2148008480 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2148016130 a2148008480 (by decide +kernel) (by decide +kernel) r67))
  · exact Or.inl (branch_weaken a2148007968 a2148010016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148010016 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007968 a2148016160 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148016160 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2148007968 a2148040736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040736 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2148007968 a2148139040 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139040 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2148007968 a2148007968 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007968 a2150105120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105120 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007968 a2156396576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396576 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2148007968 a2181562400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562400 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007968 a2282225696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225696 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007968 a2684878880 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878880 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2148007968 a2148007968 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007968 a10737942560 ((4,0),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a2148007968 a36507746336 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507746336) (by decide +kernel) (transport p5_24031 p4_1230 a537395714 a36507746336 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2148007968 a139586961440 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961440 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2148007968 a551903821856 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821856 a551912243306 (by decide +kernel) r124))

def a2148007938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false)}

def a2148008450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,3),false)}

def a2148009986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,3),false)}

def a2148040706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,3),false)}

def a2148139010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,3),false)}

def a2150105090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,3),false)}

def a2684878850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false)}

def a36507746306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,1),false)}

def a551903821826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,3),false)}

theorem r290 : RobS (insert first (PHP 5 4)) 2 (↑a2148007938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2148007938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007938 a2148007946 (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a2148007946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2148007938 a2148007970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007970 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2148007938 a2148008066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008066 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148008450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008450 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2148007938 a2148009986 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009986 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148016130 ((1,2),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a2148007938 a2148040706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040706 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2148007938 a2148139010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139010 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a2150105090 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2156396546 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a2148007938 a2181562370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562370 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2282225666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225666 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2684878850 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878850 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a10737942530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2148007938 a36507746306 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507746306) (by decide +kernel) (transport p5_24031 p4_1032 a537395714 a36507746306 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2148007938 a139586961410 ((4,2),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a2148007938 a551903821826 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821826 a551912243306 (by decide +kernel) r124))

def a34078752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false)}

def a34079264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((3,0),false)}

def a34080800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((3,0),false)}

def a34086944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((3,0),false)}

def a36175904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,0),false)}

def a42467360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,0),false)}

def a8624013344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,0),false)}

def a34393817120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,1),false)}

theorem r291 : RobS (insert first (PHP 5 4)) 2 (↑a34078752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34078752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34078752 a34078754 (by decide +kernel) (cube_mono a34078754 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34078752 a34078754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078754 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078752 a34078760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078760 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34078752 a34078752 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078752 a34078880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078880 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078752 a34079264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34079264 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34078752 a34080800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34080800 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078752 a34086944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086944 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a34078752 a34111520 ((1,3),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a34078752 a34209824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209824 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34078752 a34078752 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078752 a36175904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175904 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a34078752 a42467360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467360 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a34078752 a34078752 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078752 a168296480 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296480 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078752 a570949664 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949664 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078752 a2181562400 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562400 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078752 a8624013344 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013344 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34078752 a34393817120 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393817120) (by decide +kernel) (transport p5_24301 p4_1023 a537395714 a34393817120 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a34078752 a137473032224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032224 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a34078752 a549789892640 ((4,3),false) (by decide +kernel) (by decide +kernel) r40)

def a537395202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false)}

def a537397250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false)}

def a537403394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,2),false)}

def a537526274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,2),false)}

def a545783810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,2),false)}

def a34897133570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,1),false)}

def a137976348674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,2),false)}

theorem r292 : RobS (insert first (PHP 5 4)) 2 (↑a537395202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a537395202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537395202 a537395210 (by decide +kernel) (cube_mono a537395210 a137978454170 (by decide +kernel) r125))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537395202 a537395202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395202 a537395210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395210 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395202 a537395234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395234 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395202 a537395330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395330 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395202 a537395714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395714 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a537395202 a537397250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397250 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395202 a537403394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537403394 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395202 a537427970 ((1,3),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a537395202 a537526274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526274 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a537395202 a537395202 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395202 a539492354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492354 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395202 a545783810 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783810 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a537395202 a570949634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949634 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395202 a671612930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612930 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395202 a537395202 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395202 a2684878850 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878850 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395202 a9127329794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329794 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a537395202 a34897133570 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34897133570) (by decide +kernel) (transport p5_24031 p4_1023 a537395714 a34897133570 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a537395202 a137976348674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348674 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395202 a550293209090 ((4,3),false) (by decide +kernel) (by decide +kernel) r41)

def a8913024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false)}

def a8913026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((2,3),false)}

def a8915072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((2,3),false)}

def a8921216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((2,3),false)}

def a8945792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false)}

def a8598847616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,0),false)}

def a34368651392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,1),false)}

def a137447866496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,2),false)}

theorem r293 : RobS (insert first (PHP 5 4)) 2 (↑a8913024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8913024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8913024 a8913026 (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8913024 a8913026 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a8913032 ((0,1),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a8913024 a8913056 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913056 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a8913024 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a8913536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913536 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a8913024 a8915072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8915072 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a8913024 a8921216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921216 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a8913024 a8945792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945792 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a137985925280 ((2,0),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a8913024 a8913024 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a8634565250 ((2,2),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a8913024 a8913024 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a42467456 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467456 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8913024 a143130752 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130752 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a545783936 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783936 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a8913024 a2156396672 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396672 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a8913024 a8598847616 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847616 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8913024 a34368651392 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368651392) (by decide +kernel) (transport p5_24013 p4_1302 a524810 a34368651392 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a8913024 a137447866496 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866496 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a8913024 a549764726912 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726912 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))

def a2621472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false)}

def a2621474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((2,2),false)}

def a2621600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((2,2),false)}

def a2621984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((2,2),false)}

def a2623520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((2,2),false)}

def a2629664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false)}

def a2654240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,2),false)}

def a8592556064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((4,0),false)}

def a34362359840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((4,1),false)}

def a549758435360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((4,3),false)}

theorem r294 : RobS (insert first (PHP 5 4)) 2 (↑a2621472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2621472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621472 a2621474 (by decide +kernel) (cube_mono a2621474 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621472 a2621474 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621474 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621472 a2621480 ((0,1),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a2621472 a2621472 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621472 a2621600 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621600 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621472 a2621984 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621984 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a2621472 a2623520 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623520 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a2621472 a2629664 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2629664 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621472 a2654240 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654240 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a2621472 a551910277280 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2621472 a2621472 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621472 a2621472 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621472 a8634565154 ((2,3),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a2621472 a36175904 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175904 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a2621472 a136839200 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839200 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621472 a539492384 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492384 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a2621472 a2150105120 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105120 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621472 a8592556064 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556064 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a2621472 a34362359840 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34362359840) (by decide +kernel) (transport p5_24013 p4_1203 a524810 a34362359840 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2621472 a137441574944 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574944 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a2621472 a549758435360 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435360 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a10485888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false)}

def a10485890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((2,3),false)}

def a10485896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((2,3),false)}

def a10486400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((2,3),false)}

def a10487936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((2,3),false)}

def a10494080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((2,3),false)}

def a10518656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false)}

def a44040320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,0),false)}

def a144703616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,1),false)}

def a8600420480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((4,0),false)}

def a34370224256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((4,1),false)}

theorem r295 : RobS (insert first (PHP 5 4)) 2 (↑a10485888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10485888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10485888 a10485890 (by decide +kernel) (cube_mono a10485890 a137986318490 (by decide +kernel) r122))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10485888 a10485890 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485890 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a10485888 a10485896 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485896 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a10485888 a10485920 ((0,2),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a10485888 a10485888 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485888 a10486400 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10486400 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a10485888 a10487936 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487936 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a10485888 a10494080 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10494080 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a10485888 a10518656 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518656 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10485888 a34504837256 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a10485888 a8634565250 ((2,1),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a10485888 a10485888 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485888 a10485888 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485888 a44040320 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040320 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a10485888 a144703616 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703616 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10485888 a547356800 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356800 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a10485888 a2157969536 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969536 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a10485888 a8600420480 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420480 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a10485888 a34370224256 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34370224256) (by decide +kernel) (transport p5_20413 p4_3210 a2097674 a34370224256 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a10485888 a137449439360 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439360 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a10485888 a549766299776 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299776 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))

def a10485792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false)}

def a10485794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((2,3),false)}

def a10485800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((2,3),false)}

def a10486304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,2),false),((2,3),false)}

def a10487840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,2),false),((2,3),false)}

def a10493984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((2,3),false)}

def a10518560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((2,3),false)}

def a44040224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,0),false)}

def a144703520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,1),false)}

def a8600420384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((4,0),false)}

def a34370224160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((4,1),false)}

theorem r296 : RobS (insert first (PHP 5 4)) 2 (↑a10485792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10485792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10485792 a10485794 (by decide +kernel) (cube_mono a10485794 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10485792 a10485794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485794 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a10485792 a10485800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485800 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a10485792 a10485792 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485792 a10485920 ((0,3),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a10485792 a10486304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10486304 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a10485792 a10487840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487840 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a10485792 a10493984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10493984 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10485792 a10518560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518560 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a10485792 a34504837160 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a10485792 a8634565154 ((2,1),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a10485792 a10485792 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485792 a10485792 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485792 a44040224 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040224 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a10485792 a144703520 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703520 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10485792 a547356704 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356704 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a10485792 a2157969440 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969440 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a10485792 a8600420384 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420384 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a10485792 a34370224160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34370224160) (by decide +kernel) (transport p5_20413 p4_2310 a2097674 a34370224160 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a10485792 a137449439264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439264 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a10485792 a549766299680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299680 a551913816170 (by decide +kernel) r121))

def a8519808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false)}

def a8519816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((2,3),false)}

def a8519840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((2,3),false)}

def a8520320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((2,3),false)}

def a8528000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false)}

def a142737536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,1),false)}

def a545390720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,2),false)}

def a34368258176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,1),false)}

def a137447473280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,2),false)}

theorem r297 : RobS (insert first (PHP 5 4)) 2 (↑a8519808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8519808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519808 a8519810 (by decide +kernel) r25)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519808 a8519810 ((0,0),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a8519808 a8519816 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519816 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8519808 a8519840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519840 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8519808 a8519808 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a8520320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8520320 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a8519808 a8521856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521856 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a8519808 a8528000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8528000 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a8519808 a8552576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552576 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519808 a8519808 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a137985925280 ((2,1),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a8519808 a34504837256 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8519808 a8519808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a42074240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074240 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8519808 a142737536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737536 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519808 a545390720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390720 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a8519808 a2156003456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003456 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a8519808 a8598454400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454400 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8519808 a34368258176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368258176) (by decide +kernel) (transport p5_20413 p4_3012 a2097674 a34368258176 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8519808 a137447473280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473280 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a8519808 a549764333696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333696 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))

def a2228256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false)}

def a2228264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((2,2),false)}

def a2228384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((2,2),false)}

def a2228768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((2,2),false)}

def a2230304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((2,2),false)}

def a2236448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false)}

def a2261024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,2),false)}

def a136445984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,1),false)}

def a2149711904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,3),false)}

def a34361966624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((4,1),false)}

def a549758042144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((4,3),false)}

theorem r298 : RobS (insert first (PHP 5 4)) 2 (↑a2228256 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2228256 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2228256 a2228258 (by decide +kernel) r26)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2228256 a2228258 ((0,0),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a2228256 a2228264 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228264 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2228256 a2228256 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228256 a2228384 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228384 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2228256 a2228768 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228768 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a2228256 a2230304 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230304 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a2228256 a2236448 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2236448 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228256 a2261024 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261024 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a2228256 a2228256 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228256 a551910277280 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2228256 a2228256 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228256 a34504837160 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2228256 a35782688 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782688 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2228256 a136445984 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445984 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228256 a539099168 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099168 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a2228256 a2149711904 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711904 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228256 a8592162848 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162848 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2228256 a34361966624 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361966624) (by decide +kernel) (transport p5_20413 p4_2013 a2097674 a34361966624 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2228256 a137441181728 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181728 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a2228256 a549758042144 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042144 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a136315008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false)}

def a136315010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,1),false)}

def a136315040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,1),false)}

def a136315520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((3,1),false)}

def a136317056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((3,1),false)}

def a136323200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((3,1),false)}

def a136347776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((3,1),false)}

def a136446080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,1),false)}

def a169869440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,1),false)}

def a34496053376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,1),false)}

theorem r299 : RobS (insert first (PHP 5 4)) 2 (↑a136315008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a136315008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136315008 a136315010 (by decide +kernel) (cube_mono a136315010 a138112147610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136315008 a136315010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315010 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136315008 a136315016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315016 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136315008 a136315040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315040 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a136315008 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136315008 a136315520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a136347650 a136315520 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a136315008 a136317056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136317056 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a136323200 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136323200 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136315008 a136347776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136347776 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a136446080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136446080 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a136839296 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839296 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a136315008 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136315008 a144703616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703616 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a169869440 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869440 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a136315008 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136315008 a673185920 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185920 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136315008 a2283798656 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798656 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a8726249600 ((4,0),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a136315008 a34496053376 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496053376) (by decide +kernel) (transport p5_34201 p4_1230 a537395714 a34496053376 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a136315008 a137575268480 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268480 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136315008 a549892128896 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128896 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a142606368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false)}

def a142606370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,1),false)}

def a142606496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,1),false)}

def a142606880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((3,1),false)}

def a142608416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((3,1),false)}

def a142614560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((3,1),false)}

def a142639136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((3,1),false)}

def a142737440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,1),false)}

def a176160800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,1),false)}

def a34502344736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r300 : RobS (insert first (PHP 5 4)) 2 (↑a142606368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a142606368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142606368 a142606370 (by decide +kernel) (cube_mono a142606370 a552045936746 (by decide +kernel) r94))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142606368 a142606370 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606370 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a142606368 a142606376 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606376 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a142606368 a142606368 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606368 a142606496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606496 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a142606880 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a142614530 a142606880 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a142606368 a142608416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608416 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a142614560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a142614560 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a142606368 a142639136 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639136 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a142606368 a142737440 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737440 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a143130656 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130656 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a144703520 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703520 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a142606368 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606368 a176160800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160800 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a142606368 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606368 a679477280 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477280 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a2290090016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090016 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a142606368 a8732540960 ((4,0),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a142606368 a34502344736 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502344736) (by decide +kernel) (transport p5_34021 p4_1230 a537395714 a34502344736 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a142606368 a137581559840 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559840 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a142606368 a549898420256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420256 a552045936746 (by decide +kernel) r94))

def a134348928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false)}

def a134348930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,1),false)}

def a134348960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,1),false)}

def a134349440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,1),false)}

def a134350976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,1),false)}

def a134357120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,1),false)}

def a134381696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,1),false)}

def a671219840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,2),false)}

def a34494087296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,1),false)}

theorem r301 : RobS (insert first (PHP 5 4)) 2 (↑a134348928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134348928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348928 a134348930 (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348928 a134348930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134348936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348936 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134348928 a134348960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348960 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a134349440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349440 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134348928 a134350976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350976 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134357120 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134381600 a134357120 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a134348928 a134381696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381696 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a134873216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873216 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a136446080 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136446080 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a142737536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737536 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a167903360 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903360 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a671219840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219840 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a134348928 a2281832576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832576 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a134348928 a8724283520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283520 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134348928 a34494087296 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494087296) (by decide +kernel) (transport p5_34201 p4_1032 a537395714 a34494087296 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a134348928 a137573302400 ((4,2),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a134348928 a549890162816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134348832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false)}

def a134348834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,1),false)}

def a134349344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((3,1),false)}

def a134350880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((3,1),false)}

def a134357024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((3,1),false)}

def a2281832480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,3),false)}

def a34494087200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,1),false)}

theorem r302 : RobS (insert first (PHP 5 4)) 2 (↑a134348832 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134348832 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348832 a134348834 (by decide +kernel) (cube_mono a134348834 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348832 a134348834 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348834 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348832 a134348840 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348840 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134348832 a134348832 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348832 a134348960 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348960 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348832 a134349344 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349344 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134348832 a134350880 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350880 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348832 a134357024 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134357024 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a134348832 a134381600 ((1,3),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a134348832 a134348832 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348832 a134873120 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873120 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348832 a136445984 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445984 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348832 a142737440 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737440 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348832 a167903264 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903264 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134348832 a134348832 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348832 a671219744 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219744 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134348832 a2281832480 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832480 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134348832 a8724283424 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283424 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134348832 a34494087200 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494087200) (by decide +kernel) (transport p5_34201 p4_1023 a537395714 a34494087200 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a134348832 a137573302304 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302304 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a134348832 a549890162720 ((4,3),false) (by decide +kernel) (by decide +kernel) r43)

def a655362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false)}

def a655394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,1),false)}

def a655490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,1),false)}

def a655874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false)}

def a657410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,1),false)}

def a663554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,1),false)}

def a688130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,1),false)}

def a34360393730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,1),false)}

def a137439608834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,2),false)}

def a549756469250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,3),false)}

theorem r303 : RobS (insert first (PHP 5 4)) 2 (↑a655362 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a655362 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655362 a655370 (by decide +kernel) r23)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655362 a655362 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a655370 ((0,1),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a655362 a655394 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655394 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655490 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655490 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655874 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655874 a11425939970 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a655362 a657410 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a657410 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a663554 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663554 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a655362 a688130 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688130 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655362 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a655362 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a551910277250 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655362 a137985925154 ((2,3),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a655362 a34209794 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a655362 a134873090 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a537526274 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526274 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a655362 a2148139010 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139010 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a8590589954 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a655362 a34360393730 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360393730) (by decide +kernel) (transport p5_20413 p4_0123 a524810 a34360393730 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a655362 a137439608834 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608834 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a655362 a549756469250 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469250 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r303

end RUPResearch.KernelDominance7
