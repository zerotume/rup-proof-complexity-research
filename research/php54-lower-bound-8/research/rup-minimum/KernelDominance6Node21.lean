import KernelDominance6Node20

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2147483778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false)}

def a2147484290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,3),false)}

def a2147485826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,3),false)}

def a2147491970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147516546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,3),false)}

def a2147614850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,3),false)}

def a2148008066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,3),false)}

def a2149580930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,3),false)}

def a2155872386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,3),false)}

def a36507222146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,1),false)}

def a139586437250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,2),false)}

theorem r336 : RobS (insert first (PHP 5 4)) 2 (↑a2147483778 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147483778 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483778 a140125413530 (by decide +kernel) r135)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483778 a2147483778 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483778 a140125413530 ((0,1),false) (by decide +kernel) (by decide +kernel) r135)
  · exact Or.inl (branch_weaken a2147483778 a36641966246 ((0,2),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a2147483778 a2147483778 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483778 a2147484290 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484290 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147483778 a2147485826 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485826 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147483778 a2147491970 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491970 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147483778 a2147516546 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516546 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483778 a2147614850 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614850 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483778 a2148008066 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008066 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147483778 a2149580930 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580930 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147483778 a2155872386 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872386 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147483778 a2181038210 ((3,0),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a2147483778 a2281701506 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701506 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147483778 a2684354690 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354690 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147483778 a2147483778 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483778 a10737418370 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418370 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483778 a36507222146 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222146 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147483778 a139586437250 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437250 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147483778 a551903297666 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297666 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))

def a139586437128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,2),false)}

def a139586437130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,2),false)}

def a139586437640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,3),false),((4,2),false)}

def a139586439176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false),((4,2),false)}

def a139586445320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,2),false)}

def a139586469896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,3),false),((4,2),false)}

def a139588534280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a139594825736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a139619991560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720654856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a148176371720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r337 : RobS (insert first (PHP 5 4)) 2 (↑a139586437128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586437128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586437128 a139586437130 (by decide +kernel) (cube_mono a139586437130 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586437128 a139586437130 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437130 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a139586437128 a139586437128 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437128 a139586437160 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437160 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a139586437128 a139586437256 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437256 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a139586437128 a139586437640 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586439170 a139586437640 (by decide +kernel) (by decide +kernel) r73))
  · exact Or.inl (branch_weaken a139586437128 a139586439176 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586439176 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a139586437128 a139586445320 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445320 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a139586437128 a139586469896 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469896 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a139586437128 a139586568200 ((2,0),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a139586437128 a139586961416 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961416 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a139586437128 a139588534280 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534280 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a139586437128 a139594825736 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825736 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a139586437128 a139619991560 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991560 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a139720654856 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654856 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a140123308040 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308040 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a139586437128 a139586437128 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437128 a148176371720 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371720 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a173946175496 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175496 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a139586437128 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437128 a689342251016 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251016 a689350672490 (by decide +kernel) r113))

def a139586437122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,2),false)}

def a139586437634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false),((4,2),false)}

def a139586445314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,2),false)}

def a139586469890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,3),false),((4,2),false)}

def a139588534274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,2),false)}

def a139594825730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,3),false),((4,2),false)}

def a139619991554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720654850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a173946175490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r338 : RobS (insert first (PHP 5 4)) 2 (↑a139586437122 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586437122 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586437122 a139586437130 (by decide +kernel) (cube_mono a139586437130 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586437122 a139586437122 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437122 a139586437130 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437130 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a139586437122 a139586437154 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437154 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a139586437122 a139586437250 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437250 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a139586437122 a139586437634 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437634 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a139586437122 a139586439170 ((1,1),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a139586437122 a139586445314 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445314 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a139586437122 a139586469890 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469890 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a139586437122 a139586568194 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568194 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a139586437122 a139586961410 ((2,1),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a139586437122 a139588534274 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534274 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a139586437122 a139594825730 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825730 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a139586437122 a139619991554 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991554 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437122 a139720654850 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654850 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437122 a140123308034 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308034 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a139586437122 a139586437122 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437122 a148176371714 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371714 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437122 a173946175490 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437122 a139586437122 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437122 a689342251010 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251010 a689350672490 (by decide +kernel) r113))

def a10737418248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false)}

def a10737418760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,3),false),((4,0),false)}

def a10737420296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false),((4,0),false)}

def a10737451016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,3),false),((4,0),false)}

def a10737549320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,0),false)}

def a10745806856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,3),false),((4,0),false)}

def a10871635976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,0),false)}

def a11274289160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r339 : RobS (insert first (PHP 5 4)) 2 (↑a10737418248 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10737418248 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737418248 a10737418250 (by decide +kernel) (cube_mono a10737418250 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737418248 a10737418250 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418250 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a10737418248 a10737418248 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418248 a10737418280 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418280 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a10737418248 a10737418376 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418376 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10737418248 a10737418760 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418760 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10737418248 a10737420296 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737420296 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10737418248 a10737426440 ((1,2),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a10737418248 a10737451016 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451016 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a10737418248 a10737549320 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549320 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10737418248 a10737942536 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942536 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10737418248 a10739515400 ((2,2),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a10737418248 a10745806856 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806856 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a10737418248 a10770972680 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972680 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10737418248 a10871635976 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635976 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a10737418248 a11274289160 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289160 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a10737418248 a10737418248 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418248 a10737418248 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418248 a45097156616 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156616 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418248 a148176371720 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371720 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418248 a560493232136 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232136 a560501653610 (by decide +kernel) r115))

def a36507222018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,1),false)}

def a36507222530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false),((4,1),false)}

def a36507224066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,1),false)}

def a36507254786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,3),false),((4,1),false)}

def a36507746306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,1),false)}

def a36515610626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,3),false),((4,1),false)}

def a36540776450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,1),false)}

def a37044092930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((3,3),false),((4,1),false)}

theorem r340 : RobS (insert first (PHP 5 4)) 2 (↑a36507222018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a36507222018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36507222018 a36507222026 (by decide +kernel) (cube_mono a36507222026 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36507222018 a36507222018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507222018 a36507222026 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222026 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a36507222018 a36507222050 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222050 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a36507222018 a36507222146 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222146 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36507222018 a36507222530 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222530 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a36507222018 a36507224066 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507224066 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36507222018 a36507230210 ((1,2),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a36507222018 a36507254786 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507254786 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a36507222018 a36507353090 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507353090 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a36507222018 a36507746306 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507746306 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36507222018 a36509319170 ((2,2),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a36507222018 a36515610626 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515610626 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a36507222018 a36540776450 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776450 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a36507222018 a36641439746 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641439746 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36507222018 a37044092930 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044092930 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a36507222018 a36507222018 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507222018 a45097156610 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156610 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507222018 a36507222018 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507222018 a173946175490 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507222018 a586263035906 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263035906 a586271457386 (by decide +kernel) r114))

def a2684354592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false)}

def a2684354594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((3,3),false)}

def a2684354600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((3,3),false)}

def a2684355104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,2),false),((3,3),false)}

def a2684356640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,2),false),((3,3),false)}

def a2684362784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,2),false),((3,3),false)}

def a2684387360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,2),false),((3,3),false)}

def a2684485664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,2),false),((3,3),false)}

def a2684878880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,2),false),((3,3),false)}

theorem r341 : RobS (insert first (PHP 5 4)) 2 (↑a2684354592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2684354592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2684354592 a2684354594 (by decide +kernel) (cube_mono a2684354594 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2684354592 a2684354594 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354594 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a2684354592 a2684354600 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354600 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a2684354592 a2684354592 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354592 a2684354720 ((0,3),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a2684354592 a2684355104 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684355104 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a2684354592 a2684356640 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356640 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a2684354592 a2684362784 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362784 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2684354592 a2684387360 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387360 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a2684354592 a2684485664 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485664 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a2684354592 a2684878880 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878880 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2684354592 a2686451744 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451744 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a2684354592 a2692743200 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743200 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a2684354592 a37145282600 ((3,0),false) (by decide +kernel) (by decide +kernel) r145)
  · exact Or.inl (branch_weaken a2684354592 a11425415714 ((3,1),false) (by decide +kernel) (by decide +kernel) r152)
  · exact Or.inl (branch_weaken a2684354592 a2684354592 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354592 a2684354592 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354592 a11274289184 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289184 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a2684354592 a37044092960 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044092960 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2684354592 a140123308064 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308064 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a2684354592 a552440168480 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168480 a552448589930 (by decide +kernel) r116))

def a2281701384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false)}

def a2281701386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,3),false)}

def a2281701416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,3),false)}

def a2281701896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false),((3,3),false)}

def a2281703432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false),((3,3),false)}

def a2281709576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,3),false)}

def a2281734152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,3),false)}

def a2281832456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,3),false)}

def a2283798536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,3),false)}

theorem r342 : RobS (insert first (PHP 5 4)) 2 (↑a2281701384 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2281701384 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701384 a2281701386 (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701384 a2281701386 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a2281701416 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701416 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2281701384 a2281701512 ((0,3),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a2281701384 a2281701896 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701896 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2281701384 a2281703432 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703432 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2281701384 a2281709576 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2281701384 a2281734152 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734152 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2281701384 a2281832456 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832456 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a2281701384 a2282225672 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225672 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2281701384 a2283798536 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798536 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2290089992 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089992 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2281701384 a140024750120 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a11425415690 ((3,2),false) (by decide +kernel) (by decide +kernel) r153)
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a10871635976 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635976 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a2281701384 a36641439752 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641439752 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2281701384 a139720654856 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654856 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a552037515272 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515272 a552045936746 (by decide +kernel) r117))

def a671088672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false)}

def a671088674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((3,2),false)}

def a671088800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((3,2),false)}

def a671089184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,1),false),((3,2),false)}

def a671090720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,1),false),((3,2),false)}

def a671096864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,1),false),((3,2),false)}

def a671121440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((3,2),false)}

def a671219744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,2),false)}

def a679477280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261023264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,0),false)}

def a550426902560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,3),false)}

theorem r343 : RobS (insert first (PHP 5 4)) 2 (↑a671088672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a671088672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088672 a671088674 (by decide +kernel) (cube_mono a671088674 a35031353510 (by decide +kernel) r147))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088672 a671088674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088674 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671088672 a671088680 ((0,1),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a671088672 a671088672 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088672 a671088800 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088800 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671088672 a671089184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671089184 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a671088672 a671090720 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090720 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a671088672 a671096864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671096864 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a671088672 a671121440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121440 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a671088672 a671219744 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219744 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a671088672 a671612960 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612960 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671088672 a673185824 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185824 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a671088672 a679477280 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477280 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088672 a551542620320 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a671088672 a671088672 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088672 a671088672 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088672 a11425415714 ((3,3),false) (by decide +kernel) (by decide +kernel) r152)
  · exact Or.inl (branch_weaken a671088672 a9261023264 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023264 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a671088672 a35030827040 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827040 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671088672 a138110042144 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042144 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a671088672 a550426902560 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902560 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a671088648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false)}

def a671088650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,2),false)}

def a671088776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,2),false)}

def a671089160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false),((3,2),false)}

def a671090696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false),((3,2),false)}

def a671096840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,2),false)}

def a671121416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,2),false)}

def a671219720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,2),false)}

def a679477256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261023240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,0),false)}

def a550426902536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,3),false)}

theorem r344 : RobS (insert first (PHP 5 4)) 2 (↑a671088648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a671088648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088648 a671088650 (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) r146))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088648 a671088650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a671088648 a671088648 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a671088680 ((0,2),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a671088648 a671088776 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088776 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a671088648 a671089160 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671089160 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a671088648 a671090696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090696 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a671088648 a671096840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671096840 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a671088648 a671121416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121416 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a671088648 a671219720 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219720 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a671088648 a671612936 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612936 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a671088648 a673185800 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185800 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a671088648 a679477256 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477256 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a551542620296 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a671088648 a671088648 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a671088648 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a11425415690 ((3,3),false) (by decide +kernel) (by decide +kernel) r153)
  · exact Or.inl (branch_weaken a671088648 a9261023240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023240 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a671088648 a35030827016 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827016 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a671088648 a138110042120 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042120 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a671088648 a550426902536 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902536 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a570425376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false)}

def a570425384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((3,2),false)}

def a570425504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((3,2),false)}

def a570425888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,0),false),((3,2),false)}

def a570427424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,0),false),((3,2),false)}

def a570433568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,0),false),((3,2),false)}

def a570458144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,2),false)}

def a570949664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,2),false)}

def a578813984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,2),false)}

def a34930163744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,1),false)}

def a550326239264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,3),false)}

theorem r345 : RobS (insert first (PHP 5 4)) 2 (↑a570425376 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a570425376 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570425376 a570425378 (by decide +kernel) r28)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570425376 a570425378 ((0,0),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a570425376 a570425384 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425384 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570425376 a570425376 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425376 a570425504 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425504 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570425376 a570425888 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425888 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a570425376 a570427424 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427424 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a570425376 a570433568 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433568 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a570425376 a570458144 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458144 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a570425376 a570556448 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556448 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570425376 a570949664 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949664 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a570425376 a572522528 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522528 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a570425376 a578813984 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813984 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425376 a570425376 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425376 a551542620320 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570425376 a570425376 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425376 a37145282600 ((3,3),false) (by decide +kernel) (by decide +kernel) r145)
  · exact Or.inl (branch_weaken a570425376 a9160359968 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359968 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570425376 a34930163744 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163744 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a570425376 a138009378848 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378848 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a570425376 a550326239264 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239264 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a167772168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false)}

def a167772200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((3,1),false)}

def a167772296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((3,1),false)}

def a167772680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,1),false)}

def a169869320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a137606725640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923586056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r346 : RobS (insert first (PHP 5 4)) 2 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772168 a167772170 (by decide +kernel) r29)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772168 a167772170 ((0,0),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167772168 a167772296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167772168 a167772680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772680 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a167772168 a167774216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774216 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a167772168 a167780360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a167772168 a167804936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a167772168 a167903240 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903240 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167772168 a168296456 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296456 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a167772168 a169869320 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869320 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a176160776 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160776 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a551542620296 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a140024750120 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a8757706760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167772168 a34527510536 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510536 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a167772168 a137606725640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725640 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a549923586056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586056 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549890031648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,3),false)}

def a549890031650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,3),false)}

def a549890031656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,3),false)}

def a549890032160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,1),false),((4,3),false)}

def a549890033696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,1),false),((4,3),false)}

def a549890039840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890064416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,3),false)}

def a549890555936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((4,3),false)}

def a549898420256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,3),false)}

def a549923586080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a558479966240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,0),false),((4,3),false)}

theorem r347 : RobS (insert first (PHP 5 4)) 2 (↑a549890031648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890031648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890031648 a549890031650 (by decide +kernel) (cube_mono a549890031650 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890031648 a549890031650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031650 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031648 a549890031656 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031656 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031648 a549890031648 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031648 a549890031776 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031776 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549890031648 a549890032160 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549890039810 a549890032160 (by decide +kernel) (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a549890031648 a549890033696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033696 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549890031648 a549890039840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890039840 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549890064416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064416 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031648 a549890162720 ((2,0),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a549890031648 a549890555936 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555936 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549890031648 a549892128800 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128800 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549898420256 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420256 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031648 a549923586080 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586080 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549890031648 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031648 a550426902560 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902560 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a552037515296 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515296 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031648 a558479966240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966240 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a584249770016 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249770016 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549890031648 a687328985120 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985120 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549890031648 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a550292684808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,3),false)}

def a550292684810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,3),false)}

def a550292684840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,3),false)}

def a550292685320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false),((4,3),false)}

def a550292686856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292693000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((4,3),false)}

def a550292717576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,3),false)}

def a550294781960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301073416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326239240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a558882619400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r348 : RobS (insert first (PHP 5 4)) 2 (↑a550292684808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550292684808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292684808 a550292684810 (by decide +kernel) (cube_mono a550292684810 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292684808 a550292684810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684810 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684808 a550292684840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684840 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684808 a550292684936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684936 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a550292684808 a550292685320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550292686850 a550292685320 (by decide +kernel) (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550292684808 a550292686856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292686856 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a550292684808 a550292693000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292693000 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a550292684808 a550292717576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717576 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684808 a550292815880 ((2,0),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a550292684808 a550293209096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209096 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a550292684808 a550294781960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781960 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a550292684808 a550301073416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073416 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684808 a550326239240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239240 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550426902536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902536 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684808 a552440168456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168456 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684808 a558882619400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619400 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a584652423176 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423176 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a687731638280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638280 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789368352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,3),false)}

def a549789368354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,3),false)}

def a549789368360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((4,3),false)}

def a549789368864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,0),false),((4,3),false)}

def a549789370400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,0),false),((4,3),false)}

def a549789376544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789401120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,3),false)}

def a549789499424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((4,3),false)}

def a549797756960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a584149106720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,1),false),((4,3),false)}

theorem r349 : RobS (insert first (PHP 5 4)) 2 (↑a549789368352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549789368352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789368352 a549789368354 (by decide +kernel) (cube_mono a549789368354 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789368352 a549789368354 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368354 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368352 a549789368360 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368360 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368352 a549789368352 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368352 a549789368480 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368480 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549789368352 a549789368864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368864 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549789368352 a549789370400 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549789376520 a549789370400 (by decide +kernel) (by decide +kernel) r74))
  · exact Or.inl (branch_weaken a549789368352 a549789376544 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789376544 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a549789401120 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401120 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368352 a549789499424 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499424 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549789368352 a549789892640 ((2,1),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a549789368352 a549791465504 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465504 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a549797756960 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756960 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368352 a549789368352 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368352 a549923586080 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586080 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a550326239264 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239264 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a551936852000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852000 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368352 a558379302944 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302944 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549789368352 a584149106720 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106720 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549789368352 a687228321824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321824 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549789368352 a549789368352 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789368328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,3),false)}

def a549789368330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,3),false)}

def a549789368840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((4,3),false)}

def a549789370376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((4,3),false)}

def a549789401096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,3),false)}

def a549789499400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((4,3),false)}

def a549797756936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,3),false)}

def a687228321800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r350 : RobS (insert first (PHP 5 4)) 2 (↑a549789368328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549789368328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789368328 a549789368330 (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789368328 a549789368330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368328 a549789368360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368360 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368328 a549789368456 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368456 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549789368328 a549789368840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368840 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549789368328 a549789370376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789370376 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a549789368328 a549789376520 ((1,2),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a549789368328 a549789401096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401096 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368328 a549789499400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499400 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549789368328 a549789892616 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892616 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a549789368328 a549791465480 ((2,2),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a549789368328 a549797756936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756936 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368328 a549923586056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586056 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a550326239240 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239240 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a551936851976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851976 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a549789368328 a558379302920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302920 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549789368328 a584149106696 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106696 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a549789368328 a687228321800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321800 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2181038082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false)}

def a2181038090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,3),false)}

def a2181038114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,3),false)}

def a2181038594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false),((3,3),false)}

def a2181040130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,3),false)}

def a2181046274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,3),false)}

def a2181070850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,3),false)}

def a2181562370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,3),false)}

def a2183135234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,3),false)}

theorem r351 : RobS (insert first (PHP 5 4)) 2 (↑a2181038082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2181038082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038082 a2181038090 (by decide +kernel) (cube_mono a2181038090 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038082 a2181038082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038082 a2181038090 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038090 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2181038082 a2181038114 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038114 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2181038082 a2181038210 ((0,3),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a2181038082 a2181038594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038594 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2181038082 a2181040130 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040130 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2181038082 a2181046274 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046274 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038082 a2181070850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070850 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2181038082 a2181169154 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169154 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2181038082 a2181562370 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562370 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2181038082 a2183135234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135234 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038082 a2189426690 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426690 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2181038082 a2181038082 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038082 a140024750114 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181038082 a37145282570 ((3,2),false) (by decide +kernel) (by decide +kernel) r148)
  · exact Or.inl (branch_weaken a2181038082 a2181038082 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038082 a10770972674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972674 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2181038082 a36540776450 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776450 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2181038082 a139619991554 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991554 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038082 a551936851970 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851970 a551945273450 (by decide +kernel) r118))

#print axioms r351

end RUPResearch.KernelDominance6
