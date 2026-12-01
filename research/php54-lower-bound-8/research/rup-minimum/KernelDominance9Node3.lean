import KernelDominance9Node2

namespace RUPResearch.KernelDominance9

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137438955522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false)}

def a137438955554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,2),false)}

def a137438955650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,2),false)}

def a137438956034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,2),false)}

def a137438963714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,2),false)}

def a137438988290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,2),false)}

def a137439086594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,2),false)}

def a137439479810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,2),false)}

def a137447344130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false)}

def a137472509954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,2),false)}

def a137573173250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,2),false)}

def a137975826434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false)}

def a139586439170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,2),false)}

def a146028890114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,2),false)}

def a146062616834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a171798693890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,2),false)}

def a171933436070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a687194769410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false),((4,3),false)}

theorem r48 : RobS (insert first (PHP 5 4)) 2 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438955522 a137438955530 (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a137438955530 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137438955554 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955554 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10324 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137438955650 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955650 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137438956034 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438956034 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10324 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a137438963714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438963714 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137438988290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438988290 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10342 p4_0312 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137439086594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439086594 a146062616834 (by decide +kernel) (learned_transport p5_10423 p4_0231 first a8624145065 a146062616834 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a137438955522 a137439479810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479810 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137441052674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10324 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137447344130 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137447344130) (by decide +kernel) (transport p5_01423 p4_0123 a2149582850 a137447344130 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a137438955522 a137472509954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472509954 a146062616834 (by decide +kernel) (learned_transport p5_10423 p4_0231 first a8624145065 a146062616834 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a137438955522 a137573173250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173250 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137975826434 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137975826434) (by decide +kernel) (transport p5_34012 p4_2013 a537395714 a137975826434 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a137438955522 a139586439170 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a549757913090 a139586439170 (by decide +kernel) (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a137438955522 a146028890114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890114 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a171798693890 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798693890) (by decide +kernel) (transport p5_41023 p4_1203 a2097674 a171798693890 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a687194769410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769410 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))

def a551910277248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910277280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910277760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910279296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910285440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a552447148160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,3),false)}

def a586270015616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,1),false),((4,3),false)}

theorem r49 : RobS (insert first (PHP 5 4)) 2 (↑a551910277248 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551910277248 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551910277248 a551910277250 (by decide +kernel) r16)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551910277248 a551910277250 ((0,0),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a551910277248 a551910277256 ((0,1),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a551910277248 a551910277280 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551910277256 a551910277280 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a551910277248 a551910277248 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277248 a551910277760 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551910277250 a551910277760 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a551910277248 a551910279296 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551910277256 a551910279296 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a551910277248 a551910285440 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551910277256 a551910285440 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a551910277248 a551910277248 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277248 a551910277248 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277248 a551910277248 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277248 a551910277248 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551910277248 a551910277248 ((2,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277248 a551943831680 ((3,0),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a551910277248 a552044494976 ((3,1),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a551910277248 a552447148160 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551910277248 a551910277248 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277248 a560500211840 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551943831680 a560500211840 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551910277248 a586270015616 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551910277248 a689349230720 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552044494976 a689349230720 (by decide +kernel) (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a551910277248 a551910277248 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8623620777 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false)}

def a8623653545 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8632009385 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a9160491689 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a42983359145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r50 : RobS (insert first (PHP 5 4)) 2 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623620777 a8623622825 (by decide +kernel) r17)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623620777 a8623620777 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623622825 ((1,1),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a8623620777 a8623628969 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8623620777 a8623653545 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8623622825 a8623653545 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8624145065 ((2,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a8623620777 a8625717929 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8623620777 a8632009385 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8632009385) (by decide +kernel) (transport p5_02134 p4_3120 a551911719530 a8632009385 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8757838505 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8624145065 a8757838505 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8623620777 a9160491689 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9160491689) (by decide +kernel) (transport p5_03124 p4_2130 a551911719530 a9160491689 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a10771104425 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8624145065 a10771104425 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a42983359145 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42983359145) (by decide +kernel) (transport p5_04123 p4_1230 a551911719530 a42983359145 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a146062574249 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01423 p4_0231 first a8624145065 a146062574249 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8623620777 a558379434665 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01432 p4_0321 first a8624145065 a558379434665 (by decide +kernel) (by decide +kernel) r15))

def a2621440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false)}

def a2621442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false)}

def a2621472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false)}

def a2621568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false)}

def a2621952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false)}

def a2623488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false)}

def a2629632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false)}

def a2654208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false)}

def a36175872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false)}

def a539492352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false)}

def a2150105088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false)}

def a8592556032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,0),false)}

def a8634565122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a34362359808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,1),false)}

def a137441574912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,2),false)}

def a549758435328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,3),false)}

def a551911719018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r51 : RobS (insert first (PHP 5 4)) 3 (↑a2621440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2621440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621440 a2621442 (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621440 a2621442 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a2621448 ((0,1),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a2621440 a2621472 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2621448 a2621472 (by decide +kernel) (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2621440 a2621568 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2621440 a2621952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621952 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_21034 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a2623488 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2621448 a2623488 (by decide +kernel) (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2621440 a2629632 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2621448 a2629632 (by decide +kernel) (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2621440 a2654208 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654208 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2621440 a551910277248 ((2,0),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a2621440 a2621440 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621440 a2621440 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621440 a8634565122 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2621440 a36175872 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a136839168 ((3,1),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a2621440 a539492352 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a539492352) (by decide +kernel) (transport p5_23014 p4_2103 a522 a539492352 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2621440 a2150105088 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2621440 a8592556032 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20143 p4_2130 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a34362359808 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34362359808) (by decide +kernel) (transport p5_24013 p4_1203 a522 a34362359808 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2621440 a137441574912 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a136839168 a137441574912 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a2621440 a549758435328 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) r49))

def a8202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false)}

def a655360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false)}

def a655392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false)}

def a655488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false)}

def a655872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false)}

def a657408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false)}

def a663552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false)}

def a688128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false)}

def a537526272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false)}

def a2148139008 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false)}

def a34360393728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,1),false)}

def a137439608832 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,2),false)}

def a137985925152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a549756469248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,3),false)}

theorem r52 : RobS (insert first (PHP 5 4)) 3 (↑a655360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a655360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655360 a655362 (by decide +kernel) r32)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655360 a655362 ((0,0),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a655360 a655368 ((0,1),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a655360 a655392 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655392 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a655488 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a655360 a655872 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a655362 a655872 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a655360 a657408 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a655368 a657408 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a655360 a663552 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663552 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_21034 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a688128 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688128 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a655360 a655360 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655360 a655360 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655360 a551910277248 ((2,2),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a655360 a137985925152 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a655360 a34209792 ((3,0),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a655360 a134873088 ((3,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a655360 a537526272 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537526272) (by decide +kernel) (transport p5_23014 p4_0123 a8202 a537526272 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a655360 a2148139008 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a655360 a8590589952 ((4,0),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a655360 a34360393728 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360393728) (by decide +kernel) (transport p5_24013 p4_1023 a522 a34360393728 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a655360 a137439608832 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a549756469248 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) r49))

def a131586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false)}

def a134742016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false)}

def a134742018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false)}

def a134742024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false)}

def a134742048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false)}

def a134742144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false)}

def a134742528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,1),false)}

def a134744064 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,1),false)}

def a134750208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,1),false)}

def a134774784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,1),false)}

def a143130624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false)}

def a168296448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false)}

def a671612928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false)}

def a2282225664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false)}

def a8724676608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,0),false)}

def a34494480384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,1),false)}

def a34494482598 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494522888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a137573695488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,2),false)}

def a549890555904 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,3),false)}

def a713099315208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r53 : RobS (insert first (PHP 5 4)) 3 (↑a134742016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134742016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134742016 a134742018 (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134742016 a134742018 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134742024 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134742048 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742048 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134742144 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01432 p4_0321 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134742528 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742528 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134744064 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134744064 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134750208 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134750208 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134774784 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774784 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10432 p4_0321 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134873088 ((2,0),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a134742016 a134742016 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134742016 a136839168 ((2,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a134742016 a143130624 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a143130624) (by decide +kernel) (transport p5_23014 p4_1302 a522 a143130624 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a134742016 a168296448 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a134873088 a168296448 (by decide +kernel) (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a134742016 a134742016 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134742016 a671612928 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a671612928) (by decide +kernel) (transport p5_32014 p4_1203 a522 a671612928 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a134742016 a2282225664 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a136839168 a2282225664 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a134742016 a8724676608 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676608 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a134742016 a34494480384 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494480384) (by decide +kernel) (transport p5_23401 p4_1023 a131586 a34494480384 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a134742016 a137573695488 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a134742016 a549890555904 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))

def a524802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false)}

def a2148007936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false)}

def a2148007944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false)}

def a2148007968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false)}

def a2148008064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false)}

def a2148008448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false)}

def a2148009984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false)}

def a2148016128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false)}

def a2148040704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false)}

def a2156396544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false)}

def a2181562368 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false)}

def a2684878848 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false)}

def a10737942528 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false)}

def a36507746304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,1),false)}

def a37145282568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a551903821824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,3),false)}

theorem r54 : RobS (insert first (PHP 5 4)) 3 (↑a2148007936 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2148007936 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007936 a2148007938 (by decide +kernel) r37)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007936 a2148007938 ((0,0),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a2148007936 a2148007944 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30142 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148007968 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549757911048 a2148007968 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a2148007936 a2148008064 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2148007936 a2148008448 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2148007938 a2148008448 (by decide +kernel) (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a2148007936 a2148009984 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009984 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31042 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148016128 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a549757911048 a2148016128 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a2148007936 a2148040704 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040704 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2148007936 a2148139008 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2148007936 a2148007936 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007936 a2150105088 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2148007936 a2156396544 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a2156396544) (by decide +kernel) (transport p5_23014 p4_3102 a522 a2156396544 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2148007936 a2181562368 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30142 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2282225664 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a136839168 a2282225664 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a2148007936 a2684878848 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a2684878848) (by decide +kernel) (transport p5_32014 p4_3210 a8202 a2684878848 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2148007936 a2148007936 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007936 a10737942528 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01432 p4_0321 first a549890162688 a10737942528 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a2148007936 a36507746304 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507746304) (by decide +kernel) (transport p5_42301 p4_1302 a524802 a36507746304 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2148007936 a139586961408 ((4,2),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a2148007936 a551903821824 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) r49))

def a134348800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false)}

def a134348802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false)}

def a134348808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false)}

def a134348832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false)}

def a134348928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false)}

def a134349312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false)}

def a134350848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false)}

def a134356992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false)}

def a134381568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false)}

def a136445952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false)}

def a142737408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false)}

def a167903232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false)}

def a671219712 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false)}

def a2281832448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false)}

def a8724283392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false)}

def a11425415682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a34494087168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false)}

def a34504837128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r55 : RobS (insert first (PHP 5 4)) 3 (↑a134348800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134348800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348800 a134348802 (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348800 a134348802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134348808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134348832 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137439084552 a134348832 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a134348800 a134348928 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8592031752 a134348928 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a134348800 a134349312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349312 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_31024 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134350848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350848 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21043 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134356992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a137439084552 a134356992 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a134348800 a134381568 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a8592031752 a134381568 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a134348800 a134348800 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348800 a134873088 ((2,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a134348800 a136445952 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445952 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a142737408 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a142737408) (by decide +kernel) (transport p5_23014 p4_0312 a8202 a142737408 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a134348800 a167903232 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a34209792 a167903232 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a134348800 a134348800 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348800 a671219712 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a671219712) (by decide +kernel) (transport p5_32014 p4_1203 a8202 a671219712 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a134348800 a2281832448 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a8724283392 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283392 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a34494087168 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494087168) (by decide +kernel) (transport p5_34201 p4_1023 a524802 a34494087168 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134348800 a137573302272 ((4,2),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a134348800 a549890162688 ((4,3),false) (by decide +kernel) (by decide +kernel) r24)

def a549756338176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,3),false)}

def a549756338184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,3),false)}

def a549756338208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,3),false)}

def a549756338304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,3),false)}

def a549756338688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,3),false)}

def a549756340224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,3),false)}

def a549756346368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,3),false)}

def a549756370944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,3),false)}

def a549764726784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,3),false)}

def a549789892608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,3),false)}

def a550293209088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,3),false)}

def a558346272768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,3),false)}

def a584116076544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false),((4,3),false)}

def a687195291648 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,2),false),((4,3),false)}

theorem r56 : RobS (insert first (PHP 5 4)) 3 (↑a549756338176 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549756338176 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338176 a549756338178 (by decide +kernel) r40)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338176 a549756338178 ((0,0),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a549756338176 a549756338184 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a549756338176 a549756338208 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2149580808 a549756338208 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a549756338176 a549756338304 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a549756338176 a549756338688 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549756338178 a549756338688 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a549756338176 a549756340224 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340224 a713099315208 (by decide +kernel) (learned_transport p5_10423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a549756338176 a549756346368 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2149580808 a549756346368 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a549756338176 a549756370944 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370944 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a549756338176 a549756469248 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a549756338176 a549756338176 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338176 a549758435328 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a549756338176 a549764726784 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a549764726784) (by decide +kernel) (transport p5_24013 p4_3102 a522 a549764726784 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549756338176 a549789892608 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a137573302272 a549789892608 (by decide +kernel) (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a549756338176 a549890555904 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a549756338176 a550293209088 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a550293209088) (by decide +kernel) (transport p5_23401 p4_1230 a2099202 a550293209088 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a549756338176 a551903821824 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a549756338176 a558346272768 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a549756338176 a584116076544 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584116076544) (by decide +kernel) (transport p5_42013 p4_1302 a522 a584116076544 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549756338176 a687195291648 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a549756338176 a549756338176 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a33685504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false)}

def a33685506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false)}

def a33685512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false)}

def a33685536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false)}

def a33685632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false)}

def a33686016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false)}

def a33687552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false)}

def a33693696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false)}

def a33718272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false)}

def a35782656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false)}

def a42074112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false)}

def a570556416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false)}

def a2181169152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false)}

def a8623620096 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false)}

def a8623663362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a34393423872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,1),false)}

def a137472638976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,2),false)}

def a549789499392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,3),false)}

def a725883159042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r57 : RobS (insert first (PHP 5 4)) 3 (↑a33685504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33685504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33685504 a33685506 (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33685504 a33685506 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a33685504 a33685512 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a33685504 a33685536 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685536 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a33685504 a33685632 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a33685504 a33686016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33686016 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a33685504 a33687552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33687552 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a33685504 a33693696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693696 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a33685504 a33718272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718272 a8623663362 (by decide +kernel) (learned_transport p5_10342 p4_0312 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a33685504 a33685504 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33685504 a34209792 ((2,1),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a33685504 a35782656 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8590589952 a35782656 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a33685504 a42074112 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a42074112) (by decide +kernel) (transport p5_23014 p4_0312 a522 a42074112 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a33685504 a33685504 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33685504 a167903232 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a34209792 a167903232 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a33685504 a570556416 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a570556416) (by decide +kernel) (transport p5_32014 p4_0213 a522 a570556416 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a33685504 a2181169152 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8590589952 a2181169152 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a33685504 a8623620096 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a33685504 a34393423872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393423872) (by decide +kernel) (transport p5_23401 p4_0123 a524802 a34393423872 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33685504 a137472638976 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638976 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2310 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33685504 a549789499392 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40132 p4_3210 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2147614720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false)}

def a2147614722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,3),false)}

def a2147614752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false)}

def a2147614848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,3),false)}

def a2147615232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,3),false)}

def a2147616768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,3),false)}

def a2147622912 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,3),false)}

def a2147647488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,3),false)}

def a2149711872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false)}

def a2156003328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false)}

def a2684485632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false)}

def a10737549312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,0),false)}

def a36507353088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,1),false)}

def a139586568192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,2),false)}

def a551903428608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,3),false)}

theorem r58 : RobS (insert first (PHP 5 4)) 3 (↑a2147614720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147614720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614720 a2147614722 (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614720 a2147614722 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147614728 ((0,1),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a2147614720 a2147614752 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549755944968 a2147614752 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a2147614720 a2147614848 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2147614720 a2147615232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615232 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_31024 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147616768 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147614728 a2147616768 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a2147614720 a2147622912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a549755944968 a2147622912 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a2147614720 a2147647488 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647488 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2147614720 a2147614720 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614720 a2148139008 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2147614720 a2149711872 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711872 a551910277248 (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2147614720 a2156003328 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a2156003328) (by decide +kernel) (transport p5_23014 p4_3012 a522 a2156003328 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2147614720 a2181169152 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8590589952 a2181169152 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a2147614720 a2281832448 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2684485632 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a2684485632) (by decide +kernel) (transport p5_32014 p4_2301 a8202 a2684485632 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2147614720 a2147614720 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614720 a10737549312 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549312 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30142 p4_3120 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a36507353088 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507353088) (by decide +kernel) (transport p5_24301 p4_0132 a2099202 a36507353088 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2147614720 a139586568192 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549890162688 a139586568192 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a2147614720 a551903428608 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) r49))

def a524296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false)}

def a524424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false)}

def a524808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false)}

def a526344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false)}

def a532488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false)}

def a557064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false)}

def a8912904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false)}

def a34078728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false)}

def a537395208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false)}

def a8590458888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,0),false)}

def a34360262664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,1),false)}

def a137439477768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,2),false)}

theorem r59 : RobS (insert first (PHP 5 4)) 3 (↑a524296 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524296 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524296 a524298 (by decide +kernel) r31)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524296 a524298 ((0,0),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a524296 a524296 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524296 a524328 ((0,2),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a524296 a524424 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a134217768 a524424 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a524296 a524808 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524808 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a526344 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a524296 a532488 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a557064 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557064 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10432 p4_0321 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a655368 ((2,0),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a524296 a524296 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524296 a2621448 ((2,2),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a524296 a8912904 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8912904) (by decide +kernel) (transport p5_20134 p4_1302 a522 a8912904 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a524296 a34078728 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30142 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a134742024 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a537395208 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537395208) (by decide +kernel) (transport p5_02314 p4_1203 a524802 a537395208 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a524296 a2148007944 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30142 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a8590458888 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a524296 a34360262664 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262664) (by decide +kernel) (transport p5_02413 p4_1023 a131586 a34360262664 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a524296 a137439477768 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a524296 a549756338184 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))

def a2097160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false)}

def a2097162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false)}

def a2097192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false)}

def a2097288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false)}

def a2097672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false)}

def a2099208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false)}

def a2105352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false)}

def a2129928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false)}

def a2228232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false)}

def a10485768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false)}

def a35651592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false)}

def a136314888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false)}

def a538968072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false)}

def a34361835528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false)}

def a137441050632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,2),false)}

def a137977929882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r60 : RobS (insert first (PHP 5 4)) 3 (↑a2097160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097160 a2097162 (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097160 a2097162 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2097160 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097160 a2097192 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524328 a2097192 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a2097160 a2097288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2097672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2099202 a2097672 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a2097160 a2099208 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2105352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2129928 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2147491848 a2129928 (by decide +kernel) (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a2097160 a2228232 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2621448 ((2,1),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a2097160 a2097160 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097160 a10485768 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a10485768) (by decide +kernel) (transport p5_20134 p4_2310 a8202 a10485768 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2097160 a35651592 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2147614728 a35651592 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a2097160 a136314888 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a538968072 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a538968072) (by decide +kernel) (transport p5_23014 p4_2103 a524802 a538968072 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2097160 a2149580808 ((3,3),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a2097160 a8592031752 ((4,0),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a2097160 a34361835528 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34361835528) (by decide +kernel) (transport p5_04213 p4_1203 a524802 a34361835528 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2097160 a137441050632 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a549757911048 ((4,3),false) (by decide +kernel) (by decide +kernel) r36)

def a131080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false)}

def a131112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false)}

def a131208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false)}

def a131592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false)}

def a133128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false)}

def a163848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false)}

def a8519688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false)}

def a537001992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false)}

def a8590065672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false)}

def a34359869448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false)}

theorem r61 : RobS (insert first (PHP 5 4)) 3 (↑a131080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131080 a131082 (by decide +kernel) r33)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131080 a131082 ((0,0),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a131080 a131080 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131080 a131112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a131080 a131208 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a131080 a131592 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131592 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a131080 a133128 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a139272 ((1,2),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a131080 a163848 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a33562632 a163848 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a131080 a131080 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131080 a655368 ((2,1),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a131080 a2228232 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a8519688 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8519688) (by decide +kernel) (transport p5_20134 p4_0312 a8202 a8519688 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a131080 a33685512 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a131080 a134348808 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a537001992 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537001992) (by decide +kernel) (transport p5_20314 p4_0123 a2099202 a537001992 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a131080 a2147614728 ((3,3),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a131080 a8590065672 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a131080 a34359869448 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869448) (by decide +kernel) (transport p5_04213 p4_1023 a524802 a34359869448 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a131080 a137439084552 ((4,2),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a131080 a549755944968 ((4,3),false) (by decide +kernel) (by decide +kernel) r39)

def a40 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false)}

def a552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false)}

def a8232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false)}

def a32808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false)}

def a8388648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false)}

def a33554472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false)}

def a536870952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false)}

def a2147483688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false)}

def a8589934632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,0),false)}

def a34359738408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false)}

def a137438953512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,2),false)}

def a549755813928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,3),false)}

theorem r62 : RobS (insert first (PHP 5 4)) 3 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a40 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a40 a551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35))
  · exact Or.inl (branch_weaken a40 a40 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a40 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a40 a552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a40 a2088 ((1,1),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a40 a8232 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a40 a32808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a40 a131112 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a40 a524328 ((2,1),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a40 a2097192 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524328 a2097192 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a40 a8388648 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8388648) (by decide +kernel) (transport p5_02134 p4_1230 a8202 a8388648 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a40 a33554472 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a40 a134217768 ((3,1),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a40 a536870952 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536870952) (by decide +kernel) (transport p5_03124 p4_2103 a522 a536870952 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a40 a2147483688 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a40 a8589934632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a40 a34359738408 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738408) (by decide +kernel) (transport p5_04123 p4_1203 a522 a34359738408 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a40 a137438953512 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217768 a137438953512 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a40 a549755813928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))

def a10 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false)}

def a32778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false)}

def a8388618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false)}

def a33554442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false)}

def a134217738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false)}

def a536870922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false)}

def a2147483658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false)}

def a34359738378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false)}

def a137438953482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,2),false)}

def a549755813898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,3),false)}

theorem r63 : RobS (insert first (PHP 5 4)) 3 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10 a10 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a10 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35))
  · exact Or.inl (branch_weaken a10 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a10 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a10 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a10 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a10 a131082 ((2,0),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a10 a524298 ((2,1),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a10 a2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8388618) (by decide +kernel) (transport p5_02134 p4_0132 a8202 a8388618 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a10 a33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a131082 a33554442 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a10 a134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a524298 a134217738 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a10 a536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536870922) (by decide +kernel) (transport p5_03124 p4_0123 a8202 a536870922 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a10 a2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a10 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a10 a34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738378) (by decide +kernel) (transport p5_04123 p4_1023 a522 a34359738378 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a10 a137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))

#print axioms r63

end RUPResearch.KernelDominance9
