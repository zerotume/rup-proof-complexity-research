import KernelDominance7Node20

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8592031752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false)}

def a8592032264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((4,0),false)}

def a8592033800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((4,0),false)}

def a8592039944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,0),false)}

def a42951770120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,1),false)}

theorem r336 : RobS (insert first (PHP 5 4)) 2 (↑a8592031752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8592031752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592031752 a8592031754 (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) r105))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592031752 a8592031754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a8592031784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031784 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592031752 a8592031880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031880 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031752 a8592032264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592032264 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592031752 a8592033800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033800 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592039944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039944 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031752 a8592064520 ((1,3),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a8592031752 a8592162824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162824 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592031752 a8592556040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556040 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a8600420360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420360 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a8592031752 a8625586184 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586184 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592031752 a8726249480 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249480 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a9128902664 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902664 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031752 a10739515400 ((3,3),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a42951770120 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42951770120) (by decide +kernel) (transport p5_40213 p4_1023 a2097674 a42951770120 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8592031752 a146030985224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985224 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031752 a558347845640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845640 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137447342082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,2),false)}

def a137447342594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((4,2),false)}

def a137447350274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,2),false)}

def a137447374850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((4,2),false)}

def a137447866370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((4,2),false)}

def a171807080450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,1),false),((4,2),false)}

theorem r337 : RobS (insert first (PHP 5 4)) 2 (↑a137447342082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137447342082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447342082 a137447342090 (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447342082 a137447342082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342082 a137447342090 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137447342082 a137447342114 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342114 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137447342082 a137447342210 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342210 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137447342082 a137447342594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342594 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137447342082 a137447344130 ((1,1),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a137447342082 a137447350274 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350274 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137447342082 a137447374850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374850 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137447342082 a137447473154 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473154 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a137447342082 a137447866370 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866370 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a137447342082 a137449439234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439234 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137447342082 a137447342082 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342082 a137480896514 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896514 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137447342082 a137581559810 ((3,1),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a137447342082 a137984212994 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212994 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137447342082 a139594825730 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825730 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137447342082 a146037276674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276674 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342082 a171807080450 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171807080450) (by decide +kernel) (transport p5_40213 p4_1203 a8396810 a171807080450 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137447342082 a137447342082 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342082 a687203155970 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155970 a689350672490 (by decide +kernel) r92))

def a549757911042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,3),false)}

def a549757911554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((4,3),false)}

def a549757919234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757943810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758435330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((4,3),false)}

def a584117649410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,1),false),((4,3),false)}

theorem r338 : RobS (insert first (PHP 5 4)) 2 (↑a549757911042 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549757911042 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757911042 a549757911050 (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757911042 a549757911042 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911042 a549757911050 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911042 a549757911074 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911074 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911042 a549757911170 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911170 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549757911042 a549757911554 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911554 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549757911042 a549757913090 ((1,1),false) (by decide +kernel) (by decide +kernel) r135)
  · exact Or.inl (branch_weaken a549757911042 a549757919234 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919234 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549757911042 a549757943810 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943810 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911042 a549758042114 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042114 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911042 a549758435330 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435330 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911042 a549757911042 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911042 a549766299650 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299650 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911042 a549791465474 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465474 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549757911042 a549892128770 ((3,1),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a549757911042 a550294781954 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781954 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549757911042 a551905394690 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394690 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911042 a558347845634 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845634 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911042 a584117649410 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584117649410) (by decide +kernel) (transport p5_40213 p4_1302 a8396810 a584117649410 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549757911042 a687196864514 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864514 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549757911042 a549757911042 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549756338178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,3),false)}

def a549756338690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((4,3),false)}

def a549756340226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,3),false)}

def a549756370946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,3),false)}

def a584116076546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false),((4,3),false)}

def a687195291650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r339 : RobS (insert first (PHP 5 4)) 2 (↑a549756338178 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549756338178 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338178 a549756338186 (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338178 a549756338186 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338178 a549756338210 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338210 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338178 a549756338306 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338306 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338690 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338690 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549756338178 a549756340226 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756346370 ((1,2),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a549756338178 a549756370946 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370946 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338178 a549756469250 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469250 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338178 a549758435330 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435330 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549764726786 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338178 a549789892610 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549756338178 a549890555906 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555906 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a550293209090 ((3,2),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a549756338178 a551903821826 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821826 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338178 a558346272770 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272770 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a549756338178 a584116076546 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584116076546) (by decide +kernel) (transport p5_42013 p4_1302 a2097674 a584116076546 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549756338178 a687195291650 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291650 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439477762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,2),false)}

def a137439478274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((4,2),false)}

def a137439479810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,2),false)}

def a137439485954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,2),false)}

def a171799216130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false),((4,2),false)}

theorem r340 : RobS (insert first (PHP 5 4)) 2 (↑a137439477762 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439477762 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477762 a137439477770 (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) r125))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a137439477770 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477762 a137439477794 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477794 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137439477890 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477762 a137439478274 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439478274 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137439477762 a137439479810 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479810 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137439485954 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439485954 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477762 a137439510530 ((1,3),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a137439477762 a137439608834 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608834 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a137441574914 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574914 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477762 a137447866370 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866370 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a137439477762 a137473032194 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137439477762 a137573695490 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695490 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137976348674 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348674 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477762 a139586961410 ((3,3),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a137439477762 a146029412354 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412354 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a137439477762 a171799216130 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171799216130) (by decide +kernel) (transport p5_42013 p4_1203 a2097674 a171799216130 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a687195291650 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291650 a713099315210 (by decide +kernel) r112))

def a8589967392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,0),false)}

def a8589967400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((4,0),false)}

def a8589967520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((4,0),false)}

def a8589967904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((4,0),false)}

def a8589969440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((4,0),false)}

def a8589975584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((4,0),false)}

def a8590098464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,0),false)}

def a8592064544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((4,0),false)}

def a8623521824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,0),false)}

def a9126838304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,2),false),((4,0),false)}

def a42949705760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,0),false),((4,1),false)}

def a558345781280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,0),false),((4,3),false)}

theorem r341 : RobS (insert first (PHP 5 4)) 2 (↑a8589967392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589967392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589967392 a8589967394 (by decide +kernel) (cube_mono a8589967394 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589967392 a8589967394 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967394 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589967392 a8589967400 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967400 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589967392 a8589967392 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967392 a8589967520 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967520 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a8589967392 a8589967904 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967904 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a8589967392 a8589969440 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589969440 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a8589967392 a8589975584 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975584 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a8589967392 a8589967392 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967392 a8590098464 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098464 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a8589967392 a8590491680 ((2,1),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a8589967392 a8592064544 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592064544 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a8589967392 a8598356000 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598356000 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589967392 a8623521824 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521824 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a8589967392 a8724185120 ((3,1),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a8589967392 a9126838304 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126838304 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a8589967392 a10737451040 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451040 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589967392 a8589967392 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967392 a42949705760 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949705760) (by decide +kernel) (transport p5_40123 p4_0123 a8396810 a42949705760 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a8589967392 a146028920864 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920864 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a8589967392 a558345781280 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781280 a560501653610 (by decide +kernel) r93))

def a32928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false)}

def a33440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((1,3),false)}

def a34976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((1,3),false)}

def a164000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,0),false)}

def a557216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,1),false)}

def a33587360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,0),false)}

def a134250656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,1),false)}

def a34359771296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((4,1),false)}

def a34494515366 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

theorem r342 : RobS (insert first (PHP 5 4)) 2 (↑a32928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32928 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32928 a34494515366 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32928 a8623653545 ((0,1),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a32928 a32928 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32928 a32928 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32928 a33440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33440 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a32928 a34976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34976 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a32928 a41120 ((1,2),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a32928 a32928 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32928 a164000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a164000 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32928 a557216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557216 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32928 a2130080 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130080 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a32928 a8421536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421536 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32928 a33587360 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587360 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32928 a134250656 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250656 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32928 a536903840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903840 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a32928 a2147516576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516576 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32928 a8589967520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967520 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32928 a34359771296 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771296) (by decide +kernel) (transport p5_01423 p4_3210 a2097674 a34359771296 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32928 a137438986400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986400 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a32928 a549755846816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846816 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a32904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false)}

def a33416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,3),false)}

def a41096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((1,3),false)}

def a163976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false)}

def a2130056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false)}

def a33587336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,0),false)}

def a536903816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,2),false)}

def a8589967496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,0),false)}

def a34359771272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,1),false)}

def a137438986376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,2),false)}

theorem r343 : RobS (insert first (PHP 5 4)) 2 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32904 a137977962650 (by decide +kernel) r140)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32904 a137977962650 ((0,0),false) (by decide +kernel) (by decide +kernel) r140)
  · exact Or.inl (branch_weaken a32904 a32904 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a8623653545 ((0,2),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a32904 a32904 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a33416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33416 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a34952 ((1,1),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a32904 a41096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41096 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a32904 a32904 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a163976 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163976 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32904 a557192 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557192 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a2130056 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130056 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a32904 a8421512 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421512 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a33587336 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32904 a134250632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a536903816 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903816 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a32904 a2147516552 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516552 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a8589967496 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32904 a34359771272 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771272) (by decide +kernel) (transport p5_04123 p4_1302 a524810 a34359771272 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a32904 a137438986376 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986376 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a32904 a549755846792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a32898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false)}

def a34946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((1,3),false)}

def a41090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((1,3),false)}

def a557186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false)}

def a2130050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,2),false)}

def a134250626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,1),false)}

def a536903810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,2),false)}

def a34359771266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,1),false)}

def a137438986370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,2),false)}

theorem r344 : RobS (insert first (PHP 5 4)) 2 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32898 a137977962650 (by decide +kernel) r140)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32898 a32898 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a137977962650 ((0,1),false) (by decide +kernel) (by decide +kernel) r140)
  · exact Or.inl (branch_weaken a32898 a34494515366 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32898 a32898 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a33410 ((1,0),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a32898 a34946 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34946 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a41090 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41090 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a32898 a32898 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a163970 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163970 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a557186 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557186 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a2130050 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130050 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a32898 a8421506 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421506 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a33587330 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a134250626 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a536903810 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903810 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a32898 a2147516546 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516546 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a8589967490 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a34359771266 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771266) (by decide +kernel) (transport p5_01423 p4_3012 a2097674 a34359771266 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32898 a137438986370 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986370 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a32898 a549755846786 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a171798724616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,1),false),((4,2),false)}

def a171933476360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a687194800136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,2),false),((4,3),false)}

theorem r345 : RobS (insert first (PHP 5 4)) 2 (↑a137438986248 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438986248 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438986248 a137438986250 (by decide +kernel) (cube_mono a137438986250 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438986248 a137438986250 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986250 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438986248 a137438986248 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986248 a137438986280 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986280 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438986248 a137438986376 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986376 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438986248 a137438986760 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986760 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a137438986248 a137438988296 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438988296 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a137438986248 a137438994440 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438994440 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438986248 a137438986248 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986248 a137439117320 ((2,0),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a137438986248 a137439510536 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439510536 a171933476360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933476360) (by decide +kernel) (transport p5_14023 p4_2031 a551911719530 a171933476360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438986248 a137441083400 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083400 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a137438986248 a137447374856 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374856 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438986248 a137472540680 ((3,0),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a137438986248 a137573203976 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573203976 a171933476360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933476360) (by decide +kernel) (transport p5_14023 p4_2031 a551911719530 a171933476360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438986248 a137975857160 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857160 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a137438986248 a139586469896 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469896 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438986248 a146028920840 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920840 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438986248 a171798724616 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798724616) (by decide +kernel) (transport p5_40123 p4_1230 a2097674 a171798724616 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137438986248 a137438986248 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986248 a687194800136 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194800136 a689350672490 (by decide +kernel) r92))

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

theorem r346 : RobS (insert first (PHP 5 4)) 2 (↑a137438986242 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438986242 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438986242 a137438986250 (by decide +kernel) (cube_mono a137438986250 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438986242 a137438986242 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986242 a137438986250 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986250 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438986242 a137438986274 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986274 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438986242 a137438986370 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986370 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438986242 a137438986754 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986754 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438986242 a137438988290 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438988290 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438986242 a137438994434 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438994434 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438986242 a137438986242 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986242 a137439117314 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439117314 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a137438986242 a137439510530 ((2,1),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a137438986242 a137441083394 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083394 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438986242 a137447374850 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374850 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438986242 a137472540674 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472540674 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a137438986242 a137573203970 ((3,1),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a137438986242 a137975857154 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857154 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438986242 a139586469890 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469890 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438986242 a146028920834 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920834 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438986242 a171798724610 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798724610) (by decide +kernel) (transport p5_40123 p4_1203 a8396810 a171798724610 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137438986242 a137438986242 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438986242 a687194800130 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194800130 a689350672490 (by decide +kernel) r92))

def a8589967368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false)}

def a8589967880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((4,0),false)}

def a8589969416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((4,0),false)}

def a8589975560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,0),false)}

def a8590098440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,0),false)}

def a8590491656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((4,0),false)}

def a8623521800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,0),false)}

def a8724185096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((4,0),false)}

def a42949705736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,1),false)}

def a43084457480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a558345781256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,3),false)}

theorem r347 : RobS (insert first (PHP 5 4)) 2 (↑a8589967368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589967368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589967368 a8589967370 (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589967368 a8589967370 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a8589967400 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967400 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589967368 a8589967496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a8589967368 a8589967880 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967880 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8589969416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589969416 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a8589967368 a8589975560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975560 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a8590098440 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098440 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a8589967368 a8590491656 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491656 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8592064520 ((2,2),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a8589967368 a8598355976 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355976 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589967368 a8623521800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a8589967368 a8724185096 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185096 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a9126838280 ((3,2),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a8589967368 a10737451016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451016 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a42949705736 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949705736) (by decide +kernel) (transport p5_40123 p4_1032 a2097674 a42949705736 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589967368 a146028920840 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920840 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a558345781256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781256 a560501653610 (by decide +kernel) r93))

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

theorem r348 : RobS (insert first (PHP 5 4)) 2 (↑a536903688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536903688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536903688 a536903690 (by decide +kernel) (cube_mono a536903690 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536903688 a536903690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903690 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a536903720 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903720 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536903688 a536903816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903816 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a536903688 a536904200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536904200 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a536903688 a536905736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905736 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a536903688 a536911880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536911880 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a537034760 ((2,0),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a536903688 a537427976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537427976 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a539000840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000840 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a536903688 a545292296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292296 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536903688 a570458120 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458120 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a671121416 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121416 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a2684387336 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387336 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536903688 a9126838280 ((4,0),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a536903688 a34896642056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896642056) (by decide +kernel) (transport p5_04312 p4_1230 a537395714 a34896642056 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536903688 a137975857160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857160 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a536903688 a550292717576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717576 a586808328298 (by decide +kernel) r96))

def a33587208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false)}

def a33587240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,0),false)}

def a33587720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,0),false)}

def a33589256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,0),false)}

def a33595400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false)}

def a33718280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false)}

def a34111496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,0),false)}

def a2181070856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,3),false)}

def a34393325576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,1),false)}

theorem r349 : RobS (insert first (PHP 5 4)) 2 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33587208 a33587210 (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33587208 a33587210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33587240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587240 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33587208 a33587336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a33587208 a33587720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587720 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33589256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33589256 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a33587208 a33595400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33718280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718280 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a33587208 a34111496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111496 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a35684360 ((2,2),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a33587208 a41975816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975816 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a167804936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a570458120 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458120 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a2181070856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070856 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33587208 a8623521800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a33587208 a34393325576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393325576) (by decide +kernel) (transport p5_04312 p4_1032 a537395714 a34393325576 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33587208 a137472540680 ((4,2),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a33587208 a549789401096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401096 a551945273450 (by decide +kernel) r95))

def a134250528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false)}

def a134250530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,1),false)}

def a134251040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((3,1),false)}

def a134252576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((3,1),false)}

def a134258720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((3,1),false)}

def a134774816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,1),false)}

def a136347680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((3,1),false)}

def a167804960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,1),false)}

def a2281734176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((3,3),false)}

def a34493988896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,1),false)}

def a137573204000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,2),false)}

theorem r350 : RobS (insert first (PHP 5 4)) 2 (↑a134250528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134250528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134250528 a134250530 (by decide +kernel) (cube_mono a134250530 a552045936746 (by decide +kernel) r94))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134250528 a134250530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250530 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134250528 a134250536 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250536 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134250528 a134250528 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250528 a134250656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250656 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250528 a134251040 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134251040 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a134250528 a134252576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134252576 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a134250528 a134258720 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134258720 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250528 a134250528 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250528 a134381600 ((2,0),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a134250528 a134774816 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774816 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250528 a136347680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136347680 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a134250528 a142639136 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639136 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134250528 a167804960 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804960 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250528 a134250528 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250528 a671121440 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121440 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a134250528 a2281734176 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734176 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134250528 a8724185120 ((4,0),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a134250528 a34493988896 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493988896) (by decide +kernel) (transport p5_34012 p4_1230 a537395714 a34493988896 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a134250528 a137573204000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573204000 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a134250528 a549890064416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064416 a552045936746 (by decide +kernel) r94))

def a134250498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false)}

def a134251010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((3,1),false)}

def a134252546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,1),false)}

def a134258690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,1),false)}

def a134381570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((3,1),false)}

def a134774786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,1),false)}

def a671121410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,2),false)}

def a2281734146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,3),false)}

def a8724185090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,0),false)}

def a34493988866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,1),false)}

theorem r351 : RobS (insert first (PHP 5 4)) 2 (↑a134250498 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134250498 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134250498 a134250506 (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) r94))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134250498 a134250498 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a134250506 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134250498 a134250530 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250530 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134250498 a134250626 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134251010 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134251010 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134252546 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134252546 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134258690 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134258690 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134250498 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a134381570 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381570 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a134250498 a134774786 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774786 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a136347650 ((2,2),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a134250498 a142639106 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639106 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134250498 a167804930 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134250498 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a671121410 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121410 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a2281734146 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734146 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134250498 a8724185090 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185090 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a134250498 a34493988866 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493988866) (by decide +kernel) (transport p5_34012 p4_1032 a537395714 a34493988866 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a134250498 a137573203970 ((4,2),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a134250498 a549890064386 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064386 a552045936746 (by decide +kernel) r94))

#print axioms r351

end RUPResearch.KernelDominance7
