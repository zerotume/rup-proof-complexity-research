import KernelDominance6Node27

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137438986248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,2),false)}

def a137438986250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,2),false)}

def a137438986760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((4,2),false)}

def a137438988296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((4,2),false)}

def a137438994440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,2),false)}

def a137439510536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((4,2),false)}

def a137441083400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,2),false)}

def a137573203976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((4,2),false)}

def a137975857160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,2),false)}

def a146028920840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,2),false)}

def a687194800136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,2),false),((4,3),false)}

theorem r448 : RobS (insert first (PHP 5 4)) 2 (↑a137438986248 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438986248 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438986248 a137438986250 (by decide +kernel) (cube_mono a137438986250 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438986248 a137438986250 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986250 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438986248 a137438986248 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986248 a137438986280 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986280 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438986248 a137438986376 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986376 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a137438986248 a137438986760 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986760 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a137438986248 a137438988296 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438988296 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a137438986248 a137438994440 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438994440 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a137438986248 a137438986248 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986248 a137439117320 ((2,0),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a137438986248 a137439510536 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439510536 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a137438986248 a137441083400 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083400 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a137438986248 a137447374856 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374856 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438986248 a137472540680 ((3,0),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a137438986248 a137573203976 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573203976 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a137438986248 a137975857160 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857160 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a137438986248 a139586469896 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469896 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438986248 a146028920840 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920840 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438986248 a171798724616 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798724616 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a137438986248 a137438986248 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986248 a687194800136 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194800136 a689350672490 (by decide +kernel) r113))

def a137438986242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,2),false)}

def a137438986754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((4,2),false)}

def a137438988290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,2),false)}

def a137438994434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((4,2),false)}

def a137439117314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((4,2),false)}

def a137441083394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,2),false)}

def a137472540674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((4,2),false)}

def a137975857154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,2),false)}

def a171798724610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,1),false),((4,2),false)}

def a687194800130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,2),false),((4,3),false)}

theorem r449 : RobS (insert first (PHP 5 4)) 2 (↑a137438986242 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438986242 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438986242 a137438986250 (by decide +kernel) (cube_mono a137438986250 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438986242 a137438986242 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986242 a137438986250 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986250 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438986242 a137438986274 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986274 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438986242 a137438986370 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986370 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a137438986242 a137438986754 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986754 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438986242 a137438988290 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438988290 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438986242 a137438994434 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438994434 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a137438986242 a137438986242 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986242 a137439117314 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439117314 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438986242 a137439510530 ((2,1),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a137438986242 a137441083394 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083394 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438986242 a137447374850 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374850 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438986242 a137472540674 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472540674 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438986242 a137573203970 ((3,1),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a137438986242 a137975857154 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857154 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438986242 a139586469890 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469890 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438986242 a146028920834 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920834 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438986242 a171798724610 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798724610 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438986242 a137438986242 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986242 a687194800130 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194800130 a689350672490 (by decide +kernel) r113))

def a8589967368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false)}

def a8589967880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((4,0),false)}

def a8589969416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((4,0),false)}

def a8589975560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,0),false)}

def a8590098440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,0),false)}

def a8590491656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((4,0),false)}

def a8623521800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,0),false)}

def a8724185096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((4,0),false)}

def a558345781256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,3),false)}

theorem r450 : RobS (insert first (PHP 5 4)) 2 (↑a8589967368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589967368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589967368 a8589967370 (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589967368 a8589967370 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a8589967400 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967400 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589967368 a8589967496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a8589967368 a8589967880 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967880 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589967368 a8589969416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589969416 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a8589967368 a8589975560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975560 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a8590098440 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098440 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a8589967368 a8590491656 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491656 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589967368 a8592064520 ((2,2),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a8589967368 a8598355976 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355976 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589967368 a8623521800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a8589967368 a8724185096 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185096 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589967368 a9126838280 ((3,2),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a8589967368 a10737451016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451016 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a42949705736 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705736 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589967368 a146028920840 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920840 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a558345781256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781256 a560501653610 (by decide +kernel) r115))

def a34359771138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,1),false)}

def a34359771650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((4,1),false)}

def a34359773186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,1),false)}

def a34359779330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((4,1),false)}

def a34359902210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((4,1),false)}

def a34360295426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,1),false)}

def a34393325570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((4,1),false)}

def a34493988866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,1),false)}

def a584115585026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,1),false),((4,3),false)}

theorem r451 : RobS (insert first (PHP 5 4)) 2 (↑a34359771138 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359771138 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359771138 a34359771146 (by decide +kernel) (cube_mono a34359771146 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359771138 a34359771138 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771138 a34359771146 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771146 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359771138 a34359771170 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771170 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359771138 a34359771266 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771266 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a34359771138 a34359771650 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771650 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359771138 a34359773186 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359773186 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a34359771138 a34359779330 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359779330 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359771138 a34359771138 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771138 a34359902210 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359902210 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a34359771138 a34360295426 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360295426 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359771138 a34361868290 ((2,2),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a34359771138 a34368159746 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368159746 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359771138 a34393325570 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393325570 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a34359771138 a34493988866 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493988866 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359771138 a34896642050 ((3,2),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a34359771138 a36507254786 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507254786 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359771138 a42949705730 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705730 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359771138 a34359771138 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771138 a171798724610 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798724610 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359771138 a584115585026 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115585026 a586271457386 (by decide +kernel) r114))

def a134250528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false)}

def a134250530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,1),false)}

def a134251040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((3,1),false)}

def a134252576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((3,1),false)}

def a134258720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((3,1),false)}

def a134774816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,1),false)}

def a136347680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((3,1),false)}

def a167804960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,1),false)}

def a2281734176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((3,3),false)}

def a137573204000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,2),false)}

theorem r452 : RobS (insert first (PHP 5 4)) 2 (↑a134250528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134250528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134250528 a134250530 (by decide +kernel) (cube_mono a134250530 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134250528 a134250530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250530 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134250528 a134250536 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250536 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134250528 a134250528 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250528 a134250656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250656 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a134250528 a134251040 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134251040 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a134250528 a134252576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134252576 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a134250528 a134258720 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134258720 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a134250528 a134250528 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250528 a134381600 ((2,0),false) (by decide +kernel) (by decide +kernel) r167)
  · exact Or.inl (branch_weaken a134250528 a134774816 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774816 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a134250528 a136347680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136347680 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a134250528 a142639136 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639136 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134250528 a167804960 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804960 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250528 a134250528 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250528 a671121440 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121440 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a134250528 a2281734176 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734176 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134250528 a8724185120 ((4,0),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a134250528 a34493988896 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493988896 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a134250528 a137573204000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573204000 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a134250528 a549890064416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064416 a552045936746 (by decide +kernel) r117))

def a536903688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false)}

def a536903690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,2),false)}

def a536904200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,2),false)}

def a536905736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,2),false)}

def a536911880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,2),false)}

def a537427976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,2),false)}

def a539000840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,2),false)}

def a570458120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,2),false)}

def a2684387336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((3,3),false)}

def a34896642056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,1),false)}

theorem r453 : RobS (insert first (PHP 5 4)) 2 (↑a536903688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536903688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536903688 a536903690 (by decide +kernel) (cube_mono a536903690 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536903688 a536903690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903690 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a536903720 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903720 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536903688 a536903816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903816 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a536903688 a536904200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536904200 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a536903688 a536905736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905736 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a536903688 a536911880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536911880 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a537034760 ((2,0),false) (by decide +kernel) (by decide +kernel) r169)
  · exact Or.inl (branch_weaken a536903688 a537427976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537427976 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a536903688 a539000840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000840 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a536903688 a545292296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292296 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536903688 a570458120 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458120 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a671121416 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121416 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a2684387336 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387336 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536903688 a9126838280 ((4,0),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a536903688 a34896642056 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896642056 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a536903688 a137975857160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857160 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a536903688 a550292717576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717576 a552448589930 (by decide +kernel) r116))

def a33587232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false)}

def a33587240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,0),false)}

def a33587744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((3,0),false)}

def a33589280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((3,0),false)}

def a33595424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((3,0),false)}

def a33718304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,0),false)}

def a35684384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((3,0),false)}

def a2181070880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,3),false)}

def a137472540704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,2),false)}

theorem r454 : RobS (insert first (PHP 5 4)) 2 (↑a33587232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33587232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33587232 a33587234 (by decide +kernel) (cube_mono a33587234 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33587232 a33587234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587234 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33587232 a33587240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587240 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33587232 a33587232 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587232 a33587360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587360 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a33587232 a33587744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587744 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a33587232 a33589280 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33589280 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a33587232 a33595424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595424 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a33587232 a33587232 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587232 a33718304 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718304 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a33587232 a34111520 ((2,1),false) (by decide +kernel) (by decide +kernel) r165)
  · exact Or.inl (branch_weaken a33587232 a35684384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35684384 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a33587232 a41975840 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975840 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33587232 a33587232 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587232 a167804960 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804960 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587232 a570458144 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458144 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a33587232 a2181070880 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070880 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33587232 a8623521824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521824 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a33587232 a34393325600 ((4,1),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a33587232 a137472540704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472540704 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a33587232 a549789401120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401120 a551945273450 (by decide +kernel) r118))

def a33587208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false)}

def a33587720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,0),false)}

def a33589256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,0),false)}

def a33595400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false)}

def a33718280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false)}

def a34111496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,0),false)}

def a2181070856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,3),false)}

def a34393325576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,1),false)}

theorem r455 : RobS (insert first (PHP 5 4)) 2 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33587208 a33587210 (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33587208 a33587210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33587240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587240 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33587208 a33587336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a33587208 a33587720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587720 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33587208 a33589256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33589256 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a33587208 a33595400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33718280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718280 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a33587208 a34111496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111496 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33587208 a35684360 ((2,2),false) (by decide +kernel) (by decide +kernel) r166)
  · exact Or.inl (branch_weaken a33587208 a41975816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975816 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a167804936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33587208 a570458120 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458120 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a2181070856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070856 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33587208 a8623521800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a33587208 a34393325576 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393325576 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33587208 a137472540680 ((4,2),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a33587208 a549789401096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401096 a551945273450 (by decide +kernel) r118))

def a536903682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false)}

def a536904194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((3,2),false)}

def a536905730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false)}

def a536911874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,2),false)}

def a537034754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((3,2),false)}

def a539000834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,2),false)}

def a671121410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,2),false)}

def a2684387330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((3,3),false)}

def a9126838274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,0),false)}

theorem r456 : RobS (insert first (PHP 5 4)) 2 (↑a536903682 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536903682 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536903682 a536903690 (by decide +kernel) (cube_mono a536903690 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536903682 a536903682 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903682 a536903690 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903690 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536903682 a536903714 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903714 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536903682 a536903810 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903810 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a536903682 a536904194 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536904194 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536903682 a536905730 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905730 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536903682 a536911874 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536911874 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a536903682 a536903682 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903682 a537034754 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537034754 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a536903682 a537427970 ((2,1),false) (by decide +kernel) (by decide +kernel) r172)
  · exact Or.inl (branch_weaken a536903682 a539000834 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000834 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536903682 a545292290 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292290 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536903682 a570458114 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458114 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903682 a671121410 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121410 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903682 a536903682 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903682 a2684387330 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387330 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536903682 a9126838274 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126838274 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a536903682 a34896642050 ((4,1),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a536903682 a137975857154 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857154 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536903682 a550292717570 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717570 a552448589930 (by decide +kernel) r116))

def a134250498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false)}

def a134251010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((3,1),false)}

def a134252546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,1),false)}

def a134258690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,1),false)}

def a134381570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((3,1),false)}

def a134774786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,1),false)}

def a2281734146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,3),false)}

def a8724185090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,0),false)}

theorem r457 : RobS (insert first (PHP 5 4)) 2 (↑a134250498 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134250498 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134250498 a134250506 (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134250498 a134250498 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a134250506 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134250498 a134250530 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250530 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134250498 a134250626 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a134250498 a134251010 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134251010 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134250498 a134252546 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134252546 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a134250498 a134258690 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134258690 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134250498 a134250498 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a134381570 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381570 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a134250498 a134774786 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774786 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134250498 a136347650 ((2,2),false) (by decide +kernel) (by decide +kernel) r171)
  · exact Or.inl (branch_weaken a134250498 a142639106 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639106 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134250498 a167804930 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134250498 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a671121410 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121410 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a2281734146 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734146 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134250498 a8724185090 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185090 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a134250498 a34493988866 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493988866 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134250498 a137573203970 ((4,2),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a134250498 a549890064386 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064386 a552045936746 (by decide +kernel) r117))

def a8352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false)}

def a8864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((1,2),false)}

def a10400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((1,2),false)}

def a139424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false)}

def a532640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,1),false)}

def a33562784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,0),false)}

def a134226080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,1),false)}

def a8589942944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((4,0),false)}

def a34359746720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((4,1),false)}

theorem r458 : RobS (insert first (PHP 5 4)) 2 (↑a8352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8352 a34494490790 (by decide +kernel) r199)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8352 a34494490790 ((0,0),false) (by decide +kernel) (by decide +kernel) r199)
  · exact Or.inl (branch_weaken a8352 a8623628969 ((0,1),false) (by decide +kernel) (by decide +kernel) r201)
  · exact Or.inl (branch_weaken a8352 a8352 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8352 a8352 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8352 a8864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8864 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a8352 a10400 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10400 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a8352 a8352 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8352 a41120 ((1,3),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a8352 a139424 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139424 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a8352 a532640 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532640 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a8352 a2105504 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105504 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8352 a8396960 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396960 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a8352 a33562784 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562784 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a8352 a134226080 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226080 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a8352 a536879264 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879264 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a8352 a2147492000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492000 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a8352 a8589942944 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942944 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a8352 a34359746720 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746720 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a8352 a137438961824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961824 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a8352 a549755822240 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822240 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))

def a8232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false)}

def a8744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,2),false)}

def a41000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((1,3),false)}

def a139304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false)}

def a8396840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,3),false)}

def a33562664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false)}

def a2147491880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,3),false)}

def a8589942824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,0),false)}

def a549755822120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,3),false)}

theorem r459 : RobS (insert first (PHP 5 4)) 2 (↑a8232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8232 a551911727210 (by decide +kernel) r191)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8232 a551911727210 ((0,0),false) (by decide +kernel) (by decide +kernel) r191)
  · exact Or.inl (branch_weaken a8232 a8232 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8232 a8232 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8232 a8623628969 ((0,3),false) (by decide +kernel) (by decide +kernel) r201)
  · exact Or.inl (branch_weaken a8232 a8744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8744 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a8232 a10280 ((1,1),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a8232 a8232 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8232 a41000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41000 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8232 a139304 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139304 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a8232 a532520 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532520 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a8232 a2105384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105384 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8232 a8396840 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396840 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8232 a33562664 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562664 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a8232 a134225960 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225960 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a8232 a536879144 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879144 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a8232 a2147491880 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491880 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8232 a8589942824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942824 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a8232 a34359746600 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746600 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a8232 a137438961704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961704 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a8232 a549755822120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822120 a551911727210 (by decide +kernel) r191))

def a8226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false)}

def a10274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((1,2),false)}

def a40994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((1,3),false)}

def a532514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,1),false)}

def a8396834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,3),false)}

def a134225954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,1),false)}

def a2147491874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,3),false)}

def a34359746594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,1),false)}

def a549755822114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,3),false)}

theorem r460 : RobS (insert first (PHP 5 4)) 2 (↑a8226 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8226 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8226 a551911727210 (by decide +kernel) r191)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8226 a8226 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8226 a551911727210 ((0,1),false) (by decide +kernel) (by decide +kernel) r191)
  · exact Or.inl (branch_weaken a8226 a8226 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8226 a34494490790 ((0,3),false) (by decide +kernel) (by decide +kernel) r199)
  · exact Or.inl (branch_weaken a8226 a8738 ((1,0),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a8226 a10274 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10274 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a8226 a8226 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8226 a40994 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40994 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8226 a139298 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139298 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a8226 a532514 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532514 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a8226 a2105378 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105378 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a8396834 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396834 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8226 a33562658 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562658 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a134225954 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225954 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a8226 a536879138 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879138 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a8226 a2147491874 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491874 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8226 a8589942818 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942818 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a34359746594 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746594 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a8226 a137438961698 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961698 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a8226 a549755822114 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822114 a551911727210 (by decide +kernel) r191))

def a549755822088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,3),false)}

def a549755822090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,3),false)}

def a549755822600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((4,3),false)}

def a549755824136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755854856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,3),false)}

def a549756346376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((4,3),false)}

def a549764210696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,3),false)}

def a549890039816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((4,3),false)}

def a551903305736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,3),false)}

def a558345756680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,3),false)}

def a687194775560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false),((4,3),false)}

theorem r461 : RobS (insert first (PHP 5 4)) 2 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755822088 a549755822090 (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) r191))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755822088 a549755822090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822088 a549755822120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822120 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a549755822088 a549755822216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822216 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755822088 a549755822600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822600 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755822088 a549755824136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824136 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822088 a549755854856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755854856 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a549755822088 a549755953160 ((2,0),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a549755822088 a549756346376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756346376 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a549755822088 a549757919240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919240 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755822088 a549764210696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210696 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755822088 a549789376520 ((3,0),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a549755822088 a549890039816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890039816 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a549755822088 a550292693000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292693000 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755822088 a551903305736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305736 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755822088 a558345756680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756680 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a584115560456 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115560456 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a549755822088 a687194775560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194775560 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755822082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,3),false)}

def a549755822594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((4,3),false)}

def a549755824130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755854850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((4,3),false)}

def a549755953154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((4,3),false)}

def a549764210690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,3),false)}

def a549789376514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((4,3),false)}

def a551903305730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,3),false)}

def a584115560450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,1),false),((4,3),false)}

def a687194775554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,2),false),((4,3),false)}

theorem r462 : RobS (insert first (PHP 5 4)) 2 (↑a549755822082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755822082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755822082 a549755822090 (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) r191))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755822082 a549755822082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822082 a549755822090 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a549755822082 a549755822114 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822114 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a549755822082 a549755822210 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822210 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755822082 a549755822594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822594 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755822082 a549755824130 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824130 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755822082 a549755822082 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822082 a549755854850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755854850 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a549755822082 a549755953154 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755953154 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755822082 a549756346370 ((2,1),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a549755822082 a549757919234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919234 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755822082 a549764210690 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210690 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755822082 a549789376514 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789376514 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755822082 a549890039810 ((3,1),false) (by decide +kernel) (by decide +kernel) r75)
  · exact Or.inl (branch_weaken a549755822082 a550292692994 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292692994 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755822082 a551903305730 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305730 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755822082 a558345756674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756674 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822082 a584115560450 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115560450 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822082 a687194775554 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194775554 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755822082 a549755822082 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8589942792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false)}

def a8589942920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((4,0),false)}

def a8589943304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((4,0),false)}

def a8589944840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((4,0),false)}

def a8590073864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,0),false)}

def a8590467080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((4,0),false)}

def a8623497224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false)}

def a8724160520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((4,0),false)}

def a146028896264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,2),false)}

theorem r463 : RobS (insert first (PHP 5 4)) 2 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589942792 a8589942794 (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) r131))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589942792 a8589942794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589942824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942824 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a8589942792 a8589942920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942920 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589942792 a8589943304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589943304 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589942792 a8589944840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589944840 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589975560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975560 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589942792 a8590073864 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073864 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a8589942792 a8590467080 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590467080 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589942792 a8592039944 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039944 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589942792 a8598331400 ((2,3),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a8589942792 a8623497224 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a8589942792 a8724160520 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724160520 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589942792 a9126813704 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813704 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589942792 a10737426440 ((3,3),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a42949681160 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949681160 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a8589942792 a146028896264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028896264 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589942792 a558345756680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756680 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r463

end RUPResearch.KernelDominance6
