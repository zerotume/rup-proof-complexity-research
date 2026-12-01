import KernelDominance6Node6

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8768782850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768782858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768782882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768782978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768784898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768791042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768815618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

theorem r112 : RobS (insert first (PHP 5 4)) 1 (↑a8768782850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8768782850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8768782850 a8768782858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782858) ((3,2),true) ((3,3),true) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551911850602 a8768782858 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782858) ((3,2),true) ((3,3),true) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551911850602 a8768782858 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768782882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782882) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_1230 RUPResearch.KernelBase.u551912243818 a8768782882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768782978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782978) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_1320 RUPResearch.KernelBase.u551912243818 a8768782978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768784898 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768784898) ((3,2),true) ((3,3),true) (good_php_transport p5_21304 p4_1230 RUPResearch.KernelBase.u551911850602 a8768784898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768791042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768791042) ((3,2),true) ((3,3),true) (good_php_transport p5_23104 p4_1230 RUPResearch.KernelBase.u551912243818 a8768791042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768815618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768815618) ((3,2),true) ((3,3),true) (good_php_transport p5_23104 p4_1320 RUPResearch.KernelBase.u551912243818 a8768815618 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a8768782850 a8768782850 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a560135242370 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560135242370) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u689889647210 a560135242370 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a148623663650 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a43128521218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128521218) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u551911850602 a43128521218 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a146207736322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146207736322) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u551912243818 a146207736322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a558524596738 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558524596738) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1320 RUPResearch.KernelBase.u551912243818 a558524596738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a689350672490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689350673002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689350674538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689350680682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689350803562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689351196778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689352769642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689384226922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689484890218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689621213290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a706665285738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r113 : RobS (insert first (PHP 5 4)) 1 (↑a689350672490 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a689350672490 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a689350672490 a689350673002 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350673002) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u551912243818 a689350673002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a689350672490 a689350672490 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350673002 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350673002) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u551912243818 a689350673002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350674538 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350674538) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u551912243818 a689350674538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350680682 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350680682) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_2013 RUPResearch.KernelBase.u551911850602 a689350680682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350803562 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350803562) ((3,2),true) ((4,1),true) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u551912243818 a689350803562 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689351196778 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689351196778) ((3,2),true) ((4,1),true) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u551912243818 a689351196778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689352769642 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689352769642) ((3,2),true) ((4,1),true) (good_php_transport p5_02413 p4_2013 RUPResearch.KernelBase.u551911850602 a689352769642 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689384226922 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689384226922) ((3,2),true) ((4,1),true) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u551912243818 a689384226922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689484890218 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689484890218) ((3,2),true) ((4,1),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u551912243818 a689484890218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a689350672490 a689621213290 ((3,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689621213290) ((3,2),true) ((3,2),true) (good_php_transport p5_01243 p4_0123 u621170172010 a689621213290 (by decide +kernel) good621170172010) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a715255220330 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715255220330) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u689889647210 a715255220330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a689350672490 a706665285738 ((4,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a706665285738) ((4,1),true) ((4,1),true) (good_php_transport p5_01243 p4_1023 u561055433322 a706665285738 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a586271457386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586271457898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586271459434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586271465578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586271588458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586271981674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586273554538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586305011818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586405675114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a655529910378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r114 : RobS (insert first (PHP 5 4)) 1 (↑a586271457386 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a586271457386 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a586271457386 a586271457898 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271457898) ((3,2),true) ((4,2),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551912243818 a586271457898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a586271457386 a586271457386 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586271457386 a586271457386 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586271457386 a586271457386 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a586271457386 a586271457386 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586271457386 a586271457898 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271457898) ((3,2),true) ((4,2),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551912243818 a586271457898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586271459434 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271459434) ((3,2),true) ((4,2),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u551911850602 a586271459434 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586271465578 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271465578) ((3,2),true) ((4,2),true) (good_php_transport p5_04123 p4_1203 RUPResearch.KernelBase.u551912243818 a586271465578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586271457386 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586271457386 a586271588458 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271588458) ((3,2),true) ((4,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u551912243818 a586271588458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586271981674 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271981674) ((3,2),true) ((4,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u551911850602 a586271981674 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586273554538 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586273554538) ((3,2),true) ((4,2),true) (good_php_transport p5_04213 p4_1203 RUPResearch.KernelBase.u551912243818 a586273554538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586271457386 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586271457386 a586305011818 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586305011818) ((3,2),true) ((4,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551912243818 a586305011818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586405675114 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586405675114) ((3,2),true) ((4,2),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u551911850602 a586405675114 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a655529910378 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655529910378) ((4,2),true) ((4,2),true) (good_php_transport p5_01243 p4_2013 u561055433322 a655529910378 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586271457386 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586271457386 a664119844970 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,2),true) ((4,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586271457386 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a586271457386 a655529910378 ((4,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655529910378) ((4,2),true) ((4,2),true) (good_php_transport p5_01243 p4_2013 u561055433322 a655529910378 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586271457386 a586271457386 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a560501653610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501654122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501655658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501661802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501784682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560502177898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560503750762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560535208042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560635871338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a561038524522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r115 : RobS (insert first (PHP 5 4)) 1 (↑a560501653610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a560501653610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560501653610 a560501654122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a560501653610 a560501653610 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501654122 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501655658 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501655658) ((3,2),true) ((4,1),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501661802 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501661802) ((3,2),true) ((4,1),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u551912243818 a560501661802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501784682 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501784682) ((3,2),true) ((4,1),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u551911850602 a560501784682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560502177898 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560502177898) ((3,2),true) ((4,1),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u551912243818 a560502177898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560503750762 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560503750762) ((3,2),true) ((4,1),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u551912243818 a560503750762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560535208042 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535208042) ((3,2),true) ((4,1),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551911850602 a560535208042 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560635871338 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560635871338) ((3,2),true) ((4,1),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u551912243818 a560635871338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a561038524522 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561038524522) ((4,1),true) ((4,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u551912243818 a561038524522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a664119844970 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,2),true) ((4,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a715255220330 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715255220330) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u689889647210 a715255220330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a552448589930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552448590442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552448591978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552448598122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552448721002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552449114218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552450687082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a561055433322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a621170172010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,2),true),((4,3),false)}

theorem r116 : RobS (insert first (PHP 5 4)) 1 (↑a552448589930 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a552448589930 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552448589930 a552448590442 (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448590442) ((4,1),true) ((4,2),true) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u551912243818 a552448590442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552448589930 a552448589930 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552448589930 a552448589930 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552448589930 a552448589930 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552448589930 a552448589930 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552448589930 a552448590442 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448590442) ((4,1),true) ((4,2),true) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u551912243818 a552448590442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a552448591978 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448591978) ((4,1),true) ((4,2),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u551912243818 a552448591978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a552448598122 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448598122) ((4,1),true) ((4,2),true) (good_php_transport p5_01324 p4_2013 RUPResearch.KernelBase.u551911850602 a552448598122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a552448589930 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552448589930 a552448721002 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448721002) ((4,1),true) ((4,2),true) (good_php_transport p5_02314 p4_0213 RUPResearch.KernelBase.u551912243818 a552448721002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a552449114218 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552449114218) ((4,1),true) ((4,2),true) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u551912243818 a552449114218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a552450687082 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552450687082) ((4,1),true) ((4,2),true) (good_php_transport p5_02314 p4_2013 RUPResearch.KernelBase.u551911850602 a552450687082 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a552448589930 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552448589930 a561055433322 ((3,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561055433322) ((4,1),true) ((4,2),true) good561055433322 (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a561189651050 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a552448589930 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552448589930 a552448589930 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552448589930 a561038524522 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561038524522) ((4,1),true) ((4,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u551912243818 a561038524522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a655529910378 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655529910378) ((4,2),true) ((4,2),true) (good_php_transport p5_01243 p4_2013 u561055433322 a655529910378 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inr (branch_weaken a552448589930 a621170172010 ((4,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a621170172010) ((4,2),true) ((4,2),true) good621170172010 (by decide +kernel)))
  · exact Or.inl (branch_weaken a552448589930 a552448589930 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a552045936746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045937258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045938794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045944938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046067818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046461034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552048033898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

theorem r117 : RobS (insert first (PHP 5 4)) 1 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552045936746 a552045937258 (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552045936746 a552045936746 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045937258 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045938794 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045938794) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u551911850602 a552045938794 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045944938 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045944938) ((3,2),true) ((4,1),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u551912243818 a552045944938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552046067818 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046067818) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551912243818 a552046067818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552046461034 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046461034) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u551911850602 a552046461034 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552048033898 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552048033898) ((3,2),true) ((4,1),true) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u551912243818 a552048033898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a689788985450 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a561189651050 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a560635871338 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560635871338) ((3,2),true) ((4,1),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u551912243818 a560635871338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a586405675114 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586405675114) ((3,2),true) ((4,2),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u551911850602 a586405675114 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a689484890218 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689484890218) ((3,2),true) ((4,1),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u551912243818 a689484890218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551945273450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945273962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945275498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945281642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945404522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945797738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551947370602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a689654767722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r118 : RobS (insert first (PHP 5 4)) 1 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551945273450 a551945273962 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551945273450 a551945273450 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273962 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945275498 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((3,2),true) ((4,1),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945281642 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945281642) ((3,2),true) ((4,1),true) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u551912243818 a551945281642 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945404522 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945404522) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551911850602 a551945404522 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945797738 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945797738) ((3,2),true) ((4,1),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u551912243818 a551945797738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551947370602 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551947370602) ((3,2),true) ((4,1),true) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u551912243818 a551947370602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a689788985450 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a551945273450 a689654767722 ((3,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689654767722) ((3,2),true) ((3,2),true) (good_php_transport p5_01234 p4_2103 u561055433322 a689654767722 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a560535208042 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535208042) ((3,2),true) ((4,1),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551911850602 a560535208042 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586305011818 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586305011818) ((3,2),true) ((4,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551912243818 a586305011818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a689384226922 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689384226922) ((3,2),true) ((4,1),true) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u551912243818 a689384226922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8590491680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590491682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590491688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590491808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590492192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590493728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590499872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590622752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a8592588832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,2),false),((4,0),false)}

def a8598880288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,3),false),((4,0),false)}

def a8624046112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,0),false),((4,0),false)}

def a9127362592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a42950230048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,0),false),((4,1),false)}

def a146029445152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,0),false),((4,2),false)}

def a558346305568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,0),false),((4,3),false)}

theorem r119 : RobS (insert first (PHP 5 4)) 1 (↑a8590491680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8590491680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590491680 a8590491682 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590491682) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u2149581322 a8590491682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590491680 a8590491682 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590491682) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u2149581322 a8590491682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491688 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590491688) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u2149581322 a8590491688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491680 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590491680 a8590491808 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590491808) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3201 RUPResearch.KernelBase.u2149581322 a8590491808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590492192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590492192) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_0312 RUPResearch.KernelBase.u2149581322 a8590492192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590493728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590493728) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_1302 RUPResearch.KernelBase.u2149581322 a8590493728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590499872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590499872) ((2,3),true) ((3,2),true) (good_php_transport p5_10423 p4_2301 RUPResearch.KernelBase.u2149581322 a8590499872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491680 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590491680 a8590622752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590622752) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u2149581322 a8590622752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491680 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590491680 a8592588832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592588832) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_2103 RUPResearch.KernelBase.u2149581322 a8592588832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8598880288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598880288) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_3102 RUPResearch.KernelBase.u2149581322 a8598880288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8624046112 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624046112) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u550293209602 a8624046112 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8724709408 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724709408) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u550293209602 a8724709408 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a9127362592 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127362592) ((2,3),true) ((3,3),true) (good_php_transport p5_03421 p4_2013 RUPResearch.KernelBase.u550293209602 a9127362592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a10737975328 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737975328) ((2,3),true) ((3,2),true) (good_php_transport p5_13420 p4_3012 RUPResearch.KernelBase.u550293209602 a10737975328 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491680 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590491680 a42950230048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950230048) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_1023 RUPResearch.KernelBase.u2149581322 a42950230048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a146029445152 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029445152) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_2013 RUPResearch.KernelBase.u2149581322 a146029445152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a558346305568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558346305568) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_3012 RUPResearch.KernelBase.u2149581322 a558346305568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34359902240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,1),false)}

def a34359902242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,0),false),((4,1),false)}

def a34359902248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false),((4,1),false)}

def a34359902368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,0),false),((4,1),false)}

def a34359902752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,0),false),((4,1),false)}

def a34359904288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,0),false),((4,1),false)}

def a34359910432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((4,1),false)}

def a34360426528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,1),false),((4,1),false)}

def a34361999392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,2),false),((4,1),false)}

def a34368290848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,3),false),((4,1),false)}

def a34494119968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false),((4,1),false)}

def a34896773152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a42949836832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,0),false),((4,1),false)}

def a171798855712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,1),false),((4,2),false)}

def a584115716128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,1),false),((4,3),false)}

theorem r120 : RobS (insert first (PHP 5 4)) 1 (↑a34359902240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34359902240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359902240 a34359902242 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359902242) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u2149581322 a34359902242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359902240 a34359902242 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359902242) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u2149581322 a34359902242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34359902248 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359902248) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1203 RUPResearch.KernelBase.u2149581322 a34359902248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34359902240 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359902240 a34359902368 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359902368) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_3201 RUPResearch.KernelBase.u2149581322 a34359902368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34359902752 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359902752) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_0312 RUPResearch.KernelBase.u2149581322 a34359902752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34359904288 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359904288) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_1302 RUPResearch.KernelBase.u2149581322 a34359904288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34359910432 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359910432) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_2301 RUPResearch.KernelBase.u2149581322 a34359910432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34359902240 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359902240 a34359902240 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359902240 a34360426528 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34360426528) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_1023 RUPResearch.KernelBase.u2149581322 a34360426528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34361999392 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361999392) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_2013 RUPResearch.KernelBase.u2149581322 a34361999392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34368290848 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368290848) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_3012 RUPResearch.KernelBase.u2149581322 a34368290848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34393456672 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393456672) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u550293209602 a34393456672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34494119968 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34494119968) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_1023 RUPResearch.KernelBase.u550293209602 a34494119968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34896773152 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896773152) ((2,3),true) ((3,3),true) (good_php_transport p5_03241 p4_2013 RUPResearch.KernelBase.u550293209602 a34896773152 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a36507385888 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507385888) ((2,3),true) ((3,2),true) (good_php_transport p5_13240 p4_3012 RUPResearch.KernelBase.u550293209602 a36507385888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a42949836832 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949836832) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0123 RUPResearch.KernelBase.u2149581322 a42949836832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a34359902240 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359902240 a171798855712 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798855712) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_2103 RUPResearch.KernelBase.u2149581322 a171798855712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34359902240 a584115716128 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584115716128) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_3102 RUPResearch.KernelBase.u2149581322 a584115716128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a8592064520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592065032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592066568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592072712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592195592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592588808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,2),false),((4,0),false)}

def a8600453128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((2,3),false),((4,0),false)}

def a8625618952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,0),false)}

def a8726282248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a42951802888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,1),false)}

def a146031017992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,2),false)}

def a558347878408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,3),false)}

theorem r121 : RobS (insert first (PHP 5 4)) 1 (↑a8592064520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8592064520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592064520 a8592064522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064522) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u2149581322 a8592064522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592064520 a8592064522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064522) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u2149581322 a8592064522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8592064552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064552) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2103 RUPResearch.KernelBase.u2149581322 a8592064552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064648) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3102 RUPResearch.KernelBase.u2149581322 a8592064648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592065032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592065032) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_0312 RUPResearch.KernelBase.u2149581322 a8592065032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592066568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592066568) ((2,3),true) ((3,2),true) (good_php_transport p5_10423 p4_1302 RUPResearch.KernelBase.u2149581322 a8592066568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592072712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592072712) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_2301 RUPResearch.KernelBase.u2149581322 a8592072712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8592195592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592195592) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u2149581322 a8592195592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592588808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592588808) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_1203 RUPResearch.KernelBase.u2149581322 a8592588808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8600453128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8600453128) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_3201 RUPResearch.KernelBase.u2149581322 a8600453128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8625618952 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625618952) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_0123 RUPResearch.KernelBase.u550293209602 a8625618952 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8726282248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726282248) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_1023 RUPResearch.KernelBase.u550293209602 a8726282248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a9128935432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9128935432) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2013 RUPResearch.KernelBase.u550293209602 a9128935432 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a10739548168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739548168) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_3012 RUPResearch.KernelBase.u550293209602 a10739548168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a42951802888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42951802888) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1023 RUPResearch.KernelBase.u2149581322 a42951802888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a146031017992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031017992) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_2013 RUPResearch.KernelBase.u2149581322 a146031017992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a558347878408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347878408) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_3012 RUPResearch.KernelBase.u2149581322 a558347878408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34361868290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,1),false)}

def a34361868298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false),((4,1),false)}

def a34361868322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,2),false),((4,1),false)}

def a34361868418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,2),false),((4,1),false)}

def a34361868802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,2),false),((4,1),false)}

def a34361870338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false),((4,1),false)}

def a34361876482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,2),false),((4,1),false)}

def a34361999362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,2),false),((4,1),false)}

def a34362392578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false),((4,1),false)}

def a34370256898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((2,3),false),((4,1),false)}

def a34395422722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34496086018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false),((4,1),false)}

def a42951802882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,0),false),((4,1),false)}

def a171800821762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,1),false),((4,2),false)}

def a584117682178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,1),false),((4,3),false)}

theorem r122 : RobS (insert first (PHP 5 4)) 1 (↑a34361868290 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34361868290 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34361868290 a34361868298 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361868298) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1023 RUPResearch.KernelBase.u2149581322 a34361868298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34361868290 a34361868290 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361868290 a34361868298 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361868298) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1023 RUPResearch.KernelBase.u2149581322 a34361868298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34361868322 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361868322) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2013 RUPResearch.KernelBase.u2149581322 a34361868322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34361868418 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361868418) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u2149581322 a34361868418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34361868802 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361868802) ((2,3),true) ((3,2),true) (good_php_transport p5_10423 p4_0312 RUPResearch.KernelBase.u2149581322 a34361868802 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34361870338 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361870338) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_1302 RUPResearch.KernelBase.u2149581322 a34361870338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34361876482 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361876482) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_2301 RUPResearch.KernelBase.u2149581322 a34361876482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34361868290 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361868290 a34361999362 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361999362) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_0213 RUPResearch.KernelBase.u2149581322 a34361999362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34362392578 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34362392578) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_1203 RUPResearch.KernelBase.u2149581322 a34362392578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34361868290 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361868290 a34370256898 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34370256898) ((3,2),true) ((3,3),true) (good_php_transport p5_21043 p4_3201 RUPResearch.KernelBase.u2149581322 a34370256898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34395422722 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395422722) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_0123 RUPResearch.KernelBase.u550293209602 a34395422722 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34496086018 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34496086018) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_1023 RUPResearch.KernelBase.u550293209602 a34496086018 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34898739202 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34898739202) ((2,3),true) ((3,3),true) (good_php_transport p5_23041 p4_2013 RUPResearch.KernelBase.u550293209602 a34898739202 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a36509351938 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509351938) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_3012 RUPResearch.KernelBase.u550293209602 a36509351938 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a42951802882 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42951802882) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0123 RUPResearch.KernelBase.u2149581322 a42951802882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a34361868290 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361868290 a171800821762 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171800821762) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_2103 RUPResearch.KernelBase.u2149581322 a171800821762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34361868290 a584117682178 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584117682178) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_3102 RUPResearch.KernelBase.u2149581322 a584117682178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a8598331400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598331402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598331432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598331528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598331912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598333448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598364168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,3),false),((4,0),false)}

def a8598462472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598855688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,3),false),((4,0),false)}

def a8600428552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((2,3),false),((4,0),false)}

def a8631885832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8732549128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a42958069768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false),((4,1),false)}

def a146037284872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false),((4,2),false)}

def a558354145288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false),((4,3),false)}

theorem r123 : RobS (insert first (PHP 5 4)) 1 (↑a8598331400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8598331400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598331400 a8598331402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331402) ((3,2),true) ((3,3),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u2149581322 a8598331402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598331400 a8598331402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331402) ((3,2),true) ((3,3),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u2149581322 a8598331402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331400 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598331400 a8598331432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331432) ((3,2),true) ((3,3),true) (good_php_transport p5_01423 p4_2103 RUPResearch.KernelBase.u2149581322 a8598331432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331528 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331528) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3102 RUPResearch.KernelBase.u2149581322 a8598331528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331912) ((3,2),true) ((3,3),true) (good_php_transport p5_14023 p4_0213 RUPResearch.KernelBase.u2149581322 a8598331912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598333448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598333448) ((3,2),true) ((3,3),true) (good_php_transport p5_10423 p4_1203 RUPResearch.KernelBase.u2149581322 a8598333448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331400 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598331400 a8598364168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598364168) ((3,2),true) ((3,3),true) (good_php_transport p5_12403 p4_3201 RUPResearch.KernelBase.u2149581322 a8598364168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598462472 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598462472) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u2149581322 a8598462472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598855688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598855688) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1302 RUPResearch.KernelBase.u2149581322 a8598855688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8600428552 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8600428552) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_2301 RUPResearch.KernelBase.u2149581322 a8600428552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331400 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598331400 a8631885832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8631885832) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u550293209602 a8631885832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8732549128 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732549128) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u550293209602 a8732549128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a9135202312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135202312) ((3,3),true) ((4,1),true) (good_php_transport p5_13402 p4_2013 RUPResearch.KernelBase.u550293209602 a9135202312 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a10745815048 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10745815048) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_3012 RUPResearch.KernelBase.u550293209602 a10745815048 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331400 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598331400 a42958069768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42958069768) ((3,2),true) ((3,3),true) (good_php_transport p5_40123 p4_1023 RUPResearch.KernelBase.u2149581322 a42958069768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a146037284872 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146037284872) ((3,2),true) ((3,3),true) (good_php_transport p5_41023 p4_2013 RUPResearch.KernelBase.u2149581322 a146037284872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a558354145288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354145288) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_3012 RUPResearch.KernelBase.u2149581322 a558354145288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34368135170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,1),false)}

def a34368135178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false),((4,1),false)}

def a34368135202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,3),false),((4,1),false)}

def a34368135298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,3),false),((4,1),false)}

def a34368135682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,3),false),((4,1),false)}

def a34368137218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false),((4,1),false)}

def a34368167938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,3),false),((4,1),false)}

def a34368266242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,3),false),((4,1),false)}

def a34368659458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,3),false),((4,1),false)}

def a34370232322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((2,3),false),((4,1),false)}

def a34401689602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a34502352898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a42958069762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,0),false),((4,1),false)}

def a171807088642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,1),false),((4,2),false)}

def a584123949058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,1),false),((4,3),false)}

theorem r124 : RobS (insert first (PHP 5 4)) 1 (↑a34368135170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34368135170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34368135170 a34368135178 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368135178) ((3,2),true) ((3,3),true) (good_php_transport p5_04123 p4_1023 RUPResearch.KernelBase.u2149581322 a34368135178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34368135170 a34368135170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368135170 a34368135178 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368135178) ((3,2),true) ((3,3),true) (good_php_transport p5_04123 p4_1023 RUPResearch.KernelBase.u2149581322 a34368135178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368135202 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368135202) ((3,2),true) ((3,3),true) (good_php_transport p5_01423 p4_2013 RUPResearch.KernelBase.u2149581322 a34368135202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368135298 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368135298) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3012 RUPResearch.KernelBase.u2149581322 a34368135298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368135682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368135682) ((3,2),true) ((3,3),true) (good_php_transport p5_10423 p4_0213 RUPResearch.KernelBase.u2149581322 a34368135682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368137218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368137218) ((3,2),true) ((3,3),true) (good_php_transport p5_14023 p4_1203 RUPResearch.KernelBase.u2149581322 a34368137218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368135170 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368135170 a34368167938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368167938) ((3,2),true) ((3,3),true) (good_php_transport p5_12043 p4_3201 RUPResearch.KernelBase.u2149581322 a34368167938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368266242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368266242) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_0312 RUPResearch.KernelBase.u2149581322 a34368266242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368659458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368659458) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_1302 RUPResearch.KernelBase.u2149581322 a34368659458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34370232322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34370232322) ((3,2),true) ((3,3),true) (good_php_transport p5_21043 p4_2301 RUPResearch.KernelBase.u2149581322 a34370232322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368135170 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368135170 a34401689602 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401689602) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u550293209602 a34401689602 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34502352898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34502352898) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_1023 RUPResearch.KernelBase.u550293209602 a34502352898 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34905006082 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34905006082) ((3,3),true) ((4,2),true) (good_php_transport p5_13042 p4_2013 RUPResearch.KernelBase.u550293209602 a34905006082 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a36515618818 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36515618818) ((3,2),true) ((4,2),true) (good_php_transport p5_23041 p4_3012 RUPResearch.KernelBase.u550293209602 a36515618818 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a42958069762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42958069762) ((3,2),true) ((3,3),true) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u2149581322 a42958069762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a34368135170 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368135170 a171807088642 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171807088642) ((3,2),true) ((3,3),true) (good_php_transport p5_41023 p4_2103 RUPResearch.KernelBase.u2149581322 a171807088642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34368135170 a584123949058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584123949058) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_3102 RUPResearch.KernelBase.u2149581322 a584123949058 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137439117320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439119368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439125512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439641608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a137441214472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((4,2),false)}

def a137447505928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,3),false),((4,2),false)}

def a137573335048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137975988232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,2),false)}

def a146029051912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,0),false),((4,2),false)}

def a171798855688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,1),false),((4,2),false)}

def a687194931208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,2),false),((4,3),false)}

theorem r125 : RobS (insert first (PHP 5 4)) 1 (↑a137439117320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137439117320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439117320 a137439117322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117322) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439117322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439117320 a137439117322 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117322) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439117322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439117352 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117352) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2103 RUPResearch.KernelBase.u2149581322 a137439117352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117448 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117448) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_3102 RUPResearch.KernelBase.u2149581322 a137439117448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117832 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117832) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_0312 RUPResearch.KernelBase.u2149581322 a137439117832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439119368 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439119368) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_1302 RUPResearch.KernelBase.u2149581322 a137439119368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439125512 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439125512) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_2301 RUPResearch.KernelBase.u2149581322 a137439125512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439641608 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439641608) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439641608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137441214472 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441214472) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u2149581322 a137441214472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137447505928 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447505928) ((3,2),true) ((3,3),true) (good_php_transport p5_21043 p4_3012 RUPResearch.KernelBase.u2149581322 a137447505928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137472671752 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472671752) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_0123 RUPResearch.KernelBase.u550293209602 a137472671752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137573335048 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335048) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1023 RUPResearch.KernelBase.u550293209602 a137573335048 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137975988232 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137975988232) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u550293209602 a137975988232 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a139586600968 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586600968) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_3012 RUPResearch.KernelBase.u550293209602 a139586600968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a146029051912 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029051912) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u2149581322 a146029051912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a171798855688 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798855688) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1203 RUPResearch.KernelBase.u2149581322 a171798855688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a687194931208 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194931208) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_3201 RUPResearch.KernelBase.u2149581322 a687194931208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549755953160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755953162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755953192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755953288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755953672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755955208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755985928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((4,3),false)}

def a549756477448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,1),false),((4,3),false)}

def a549758050312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,2),false),((4,3),false)}

def a549764341768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false),((4,3),false)}

def a549890170888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a551903436808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,3),false)}

def a558345887752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,0),false),((4,3),false)}

def a584115691528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,1),false),((4,3),false)}

def a687194906632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,2),false),((4,3),false)}

theorem r126 : RobS (insert first (PHP 5 4)) 1 (↑a549755953160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549755953160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755953160 a549755953162 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953162) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_0123 RUPResearch.KernelBase.u2149581322 a549755953162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755953160 a549755953162 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953162) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_0123 RUPResearch.KernelBase.u2149581322 a549755953162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953160 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755953160 a549755953192 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953192) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_2103 RUPResearch.KernelBase.u2149581322 a549755953192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953288 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953288) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_3102 RUPResearch.KernelBase.u2149581322 a549755953288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953672 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953672) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_0213 RUPResearch.KernelBase.u2149581322 a549755953672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755955208 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755955208) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_1203 RUPResearch.KernelBase.u2149581322 a549755955208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953160 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755953160 a549755985928 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755985928) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_3201 RUPResearch.KernelBase.u2149581322 a549755985928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953160 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755953160 a549756477448 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756477448) ((2,3),true) ((3,2),true) (good_php_transport p5_20143 p4_1023 RUPResearch.KernelBase.u2149581322 a549756477448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549758050312 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758050312) ((2,3),true) ((3,2),true) (good_php_transport p5_21043 p4_2013 RUPResearch.KernelBase.u2149581322 a549758050312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549764341768 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764341768) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u2149581322 a549764341768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549789507592 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789507592) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u550293209602 a549789507592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549890170888 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890170888) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1023 RUPResearch.KernelBase.u550293209602 a549890170888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a550292824072 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292824072) ((2,3),true) ((3,3),true) (good_php_transport p5_13204 p4_2013 RUPResearch.KernelBase.u550293209602 a550292824072 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a551903436808 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551903436808) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u550293209602 a551903436808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a558345887752 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345887752) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u2149581322 a558345887752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a584115691528 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584115691528) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1302 RUPResearch.KernelBase.u2149581322 a584115691528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a687194906632 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194906632) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_2301 RUPResearch.KernelBase.u2149581322 a687194906632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953160 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439510530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439511042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439512578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439518722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439641602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a137441607682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false),((4,2),false)}

def a137447899138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,3),false),((4,2),false)}

def a137473064962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137976381442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false),((4,2),false)}

def a146029445122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,0),false),((4,2),false)}

def a171799248898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,1),false),((4,2),false)}

def a687195324418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r127 : RobS (insert first (PHP 5 4)) 1 (↑a137439510530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137439510530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439510530 a137439510538 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510538) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439510538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137439510538 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510538) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439510538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510562 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510562) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2013 RUPResearch.KernelBase.u2149581322 a137439510562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510658 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510658) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_3012 RUPResearch.KernelBase.u2149581322 a137439510658 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439511042 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439511042) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_0312 RUPResearch.KernelBase.u2149581322 a137439511042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439512578 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439512578) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_1302 RUPResearch.KernelBase.u2149581322 a137439512578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439518722 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439518722) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_2301 RUPResearch.KernelBase.u2149581322 a137439518722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137439641602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439641602) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439641602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137441607682 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441607682) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_2103 RUPResearch.KernelBase.u2149581322 a137441607682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137447899138 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447899138) ((3,2),true) ((3,3),true) (good_php_transport p5_21043 p4_3102 RUPResearch.KernelBase.u2149581322 a137447899138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137473064962 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473064962) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u550293209602 a137473064962 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137573728258 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573728258) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u550293209602 a137573728258 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137976381442 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137976381442) ((2,3),true) ((3,3),true) (good_php_transport p5_34021 p4_2013 RUPResearch.KernelBase.u550293209602 a137976381442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a139586994178 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586994178) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_3012 RUPResearch.KernelBase.u550293209602 a139586994178 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a146029445122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029445122) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0213 RUPResearch.KernelBase.u2149581322 a146029445122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a171799248898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171799248898) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_1203 RUPResearch.KernelBase.u2149581322 a171799248898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a687195324418 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687195324418) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_3201 RUPResearch.KernelBase.u2149581322 a687195324418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

#print axioms r127

end RUPResearch.KernelDominance6
