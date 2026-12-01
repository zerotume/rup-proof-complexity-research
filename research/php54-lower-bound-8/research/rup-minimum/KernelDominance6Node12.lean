import KernelDominance6Node11

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a551911721066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a560535341418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),true),((1,1),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r192 : RobS (insert first (PHP 5 4)) 1 (↑a551911721066 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911721066 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911721066 a560535341418 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535341418) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_0213 u561055433322 a560535341418 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911721066 a551911721066 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911721066 a560535341418 ((1,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535341418) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_0213 u561055433322 a560535341418 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a560535349610 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911852138 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911852138) ((3,2),true) ((4,1),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u551912243818 a551911852138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551912245354 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912245354) ((3,2),true) ((4,1),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u551911850602 a551912245354 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551913818218 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913818218) ((3,2),true) ((4,1),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u551912243818 a551913818218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551945275498 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((3,2),true) ((4,1),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a552045938794 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045938794) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u551911850602 a552045938794 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a552448591978 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448591978) ((4,1),true) ((4,2),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u551912243818 a552448591978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a560501655658 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501655658) ((3,2),true) ((4,1),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a586271459434 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271459434) ((3,2),true) ((4,2),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u551911850602 a586271459434 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a689350674538 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350674538) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u551912243818 a689350674538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551911719530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a586406200938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,1),true),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r193 : RobS (insert first (PHP 5 4)) 1 (↑a551911719530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911719530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911719530 a586406200938 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406200938) ((3,2),true) ((4,2),true) (good_php_transport p5_02314 p4_1203 u561055433322 a586406200938 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719530 a551911719530 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719530 a586406200938 ((1,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406200938) ((3,2),true) ((4,2),true) (good_php_transport p5_02314 p4_1203 u561055433322 a586406200938 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586406209130 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((3,2),true) ((4,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911850602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911850602) ((3,2),true) ((4,1),true) RUPResearch.KernelBase.good551911850602 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551912243818 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912243818) ((3,2),true) ((4,1),true) RUPResearch.KernelBase.good551912243818 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551913816682 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913816682) ((3,2),true) ((4,1),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u551912243818 a551913816682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551945273962 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a552045937258 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a552448590442 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448590442) ((4,1),true) ((4,2),true) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u551912243818 a552448590442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a560501654122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586271457898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271457898) ((3,2),true) ((4,2),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551912243818 a586271457898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a689350673002 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350673002) ((3,2),true) ((4,1),true) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u551912243818 a689350673002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137977962650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r194 : RobS (insert first (PHP 5 4)) 1 (↑a137977962650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137977962650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977962650 a172472444570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977962650 a137977962650 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a172472444570 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a146601585050 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137978093722 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978093722) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u551912243818 a137978093722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137978486938 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978486938) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u551912243818 a137978486938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137986351258 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986351258) ((3,3),true) ((4,1),true) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u551911850602 a137986351258 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a138011517082 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011517082) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u551912243818 a138011517082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a138112180378 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112180378) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u551912243818 a138112180378 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a140125446298 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125446298) ((2,3),true) ((4,1),true) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u551911850602 a140125446298 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a146567897242 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567897242) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u551912243818 a146567897242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a172337701018 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337701018) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u551912243818 a172337701018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a687733776538 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733776538) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u551911850602 a687733776538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a137977931930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a146601552282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

theorem r195 : RobS (insert first (PHP 5 4)) 1 (↑a137977931930 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137977931930 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977931930 a146601552282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601552282) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0312 u561055433322 a146601552282 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977931930 a137977931930 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977931930 a146601552282 ((1,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601552282) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0312 u561055433322 a146601552282 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a146601585050 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137978063002 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978063002) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_0132 RUPResearch.KernelBase.u551912243818 a137978063002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137978456218 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978456218) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1032 RUPResearch.KernelBase.u551911850602 a137978456218 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a137986320538 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986320538) ((3,3),true) ((4,1),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u551912243818 a137986320538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a138011486362 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011486362) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0132 RUPResearch.KernelBase.u551912243818 a138011486362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a138112149658 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112149658) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1032 RUPResearch.KernelBase.u551911850602 a138112149658 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a140125415578 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125415578) ((2,3),true) ((4,1),true) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u551912243818 a140125415578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a146567866522 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567866522) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u551912243818 a146567866522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a172337670298 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337670298) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_1032 RUPResearch.KernelBase.u551911850602 a172337670298 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a687733745818 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733745818) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u551912243818 a687733745818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a137977930394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a172472411802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r196 : RobS (insert first (PHP 5 4)) 1 (↑a137977930394 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137977930394 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977930394 a172472411802 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472411802) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1302 u561055433322 a172472411802 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977930394 a137977930394 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977930394 a172472411802 ((1,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472411802) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1302 u561055433322 a172472411802 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a172472444570 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137978061466 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978061466) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551911850602 a137978061466 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137978454682 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978454682) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551912243818 a137978454682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137986319002 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986319002) ((3,3),true) ((4,1),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u551912243818 a137986319002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a138011484826 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011484826) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551911850602 a138011484826 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a138112148122 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112148122) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551912243818 a138112148122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a140125414042 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125414042) ((2,3),true) ((4,1),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u551912243818 a140125414042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a146567864986 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a172337668762 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337668762) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551912243818 a172337668762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a687733744282 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a34494515366 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

theorem r197 : RobS (insert first (PHP 5 4)) 1 (↑a34494515366 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34494515366 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34494515366 a172472441510 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34494515366 a34494515366 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a34494515366 a34494515366 ((0,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494515366 a34494515366 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494515366 a34494515366 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494515366 a172472441510 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a34494515366 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494515366 a43118143910 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143910) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143910 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a34494515366 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494515366 a34494646438 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34494646438) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0321 RUPResearch.KernelBase.u551912243818 a34494646438 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a34494515366 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494515366 a34496612518 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34496612518) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u551912243818 a34496612518 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a34502903974 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34502903974) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3021 RUPResearch.KernelBase.u551911850602 a34502903974 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a34528069798 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34528069798) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0321 RUPResearch.KernelBase.u551912243818 a34528069798 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a34494515366 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494515366 a35031386278 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35031386278) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u551912243818 a35031386278 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a36641999014 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36641999014) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3021 RUPResearch.KernelBase.u551911850602 a36641999014 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a43084449958 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084449958) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0321 RUPResearch.KernelBase.u551912243818 a43084449958 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a34494515366 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494515366 a171933468838 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933468838) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u551912243818 a171933468838 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494515366 a584250329254 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584250329254) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3021 RUPResearch.KernelBase.u551911850602 a584250329254 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a8623653545 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

theorem r198 : RobS (insert first (PHP 5 4)) 1 (↑a8623653545 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623653545 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623653545 a146601581225 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623653545 a8623653545 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a146601581225 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a43118143145 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((2,3),true) ((3,2),true) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8624177833 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624177833) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1320 RUPResearch.KernelBase.u551912243818 a8624177833 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8625750697 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625750697) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_2310 RUPResearch.KernelBase.u551912243818 a8625750697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8632042153 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632042153) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3120 RUPResearch.KernelBase.u551911850602 a8632042153 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8757871273 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757871273) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u551912243818 a8757871273 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a9160524457 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160524457) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_2310 RUPResearch.KernelBase.u551912243818 a9160524457 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a10771137193 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771137193) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3120 RUPResearch.KernelBase.u551911850602 a10771137193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a42983391913 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983391913) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1320 RUPResearch.KernelBase.u551912243818 a42983391913 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a146062607017 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062607017) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2310 RUPResearch.KernelBase.u551912243818 a146062607017 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a558379467433 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379467433) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3120 RUPResearch.KernelBase.u551911850602 a558379467433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a34494490790 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,1),false)}

theorem r199 : RobS (insert first (PHP 5 4)) 1 (↑a34494490790 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34494490790 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34494490790 a586406193830 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406193830) ((3,2),true) ((4,2),true) (good_php_transport p5_10234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406193830 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34494490790 a34494490790 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a34494490790 a34494490790 ((0,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494490790 a34494490790 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494490790 a34494490790 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494490790 a586406193830 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406193830) ((3,2),true) ((4,2),true) (good_php_transport p5_10234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406193830 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a34494490790 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494490790 a34494490790 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494490790 a43118143910 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143910) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143910 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a34494621862 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34494621862) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0231 RUPResearch.KernelBase.u551912243818 a34494621862 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a34494490790 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494490790 a34496587942 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34496587942) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2031 RUPResearch.KernelBase.u551911850602 a34496587942 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a34502879398 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34502879398) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u551912243818 a34502879398 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a34528045222 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34528045222) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0231 RUPResearch.KernelBase.u551912243818 a34528045222 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a34494490790 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494490790 a35031361702 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35031361702) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2031 RUPResearch.KernelBase.u551911850602 a35031361702 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a36641974438 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36641974438) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2301 RUPResearch.KernelBase.u551912243818 a36641974438 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a43084425382 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084425382) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0231 RUPResearch.KernelBase.u551912243818 a43084425382 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a34494490790 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494490790 a171933444262 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933444262) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2031 RUPResearch.KernelBase.u551911850602 a171933444262 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494490790 a584250304678 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584250304678) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2301 RUPResearch.KernelBase.u551912243818 a584250304678 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a34494483110 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

theorem r200 : RobS (insert first (PHP 5 4)) 1 (↑a34494483110 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34494483110 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34494483110 a586406193830 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406193830) ((3,2),true) ((4,2),true) (good_php_transport p5_10234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406193830 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34494483110 a34494483110 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a34494483110 a34494483110 ((0,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494483110 a34494483110 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494483110 a34494483110 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494483110 a34494483110 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494483110 a34494483110 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494483110 a586406193830 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406193830) ((3,2),true) ((4,2),true) (good_php_transport p5_10234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406193830 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a172472441510 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a34494614182 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34494614182) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0231 RUPResearch.KernelBase.u551911850602 a34494614182 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a34494483110 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494483110 a34496580262 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34496580262) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0231 RUPResearch.KernelBase.u551912243818 a34496580262 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a34502871718 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34502871718) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_0321 RUPResearch.KernelBase.u551912243818 a34502871718 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a34528037542 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34528037542) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0231 RUPResearch.KernelBase.u551911850602 a34528037542 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a34494483110 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494483110 a35031354022 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35031354022) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0231 RUPResearch.KernelBase.u551912243818 a35031354022 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a36641966758 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36641966758) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0321 RUPResearch.KernelBase.u551912243818 a36641966758 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a43084417702 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084417702) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0231 RUPResearch.KernelBase.u551911850602 a43084417702 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a34494483110 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494483110 a171933436582 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933436582) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0231 RUPResearch.KernelBase.u551912243818 a171933436582 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34494483110 a584250296998 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584250296998) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0321 RUPResearch.KernelBase.u551912243818 a584250296998 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8623628969 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false)}

theorem r201 : RobS (insert first (PHP 5 4)) 1 (↑a8623628969 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623628969 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623628969 a560535333545 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623628969 a8623628969 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a560535333545 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a43118143145 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((2,3),true) ((3,2),true) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8624153257 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624153257) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1230 RUPResearch.KernelBase.u551912243818 a8624153257 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8625726121 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625726121) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2130 RUPResearch.KernelBase.u551911850602 a8625726121 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8632017577 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632017577) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_2310 RUPResearch.KernelBase.u551912243818 a8632017577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8757846697 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757846697) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1230 RUPResearch.KernelBase.u551912243818 a8757846697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a9160499881 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160499881) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2130 RUPResearch.KernelBase.u551911850602 a9160499881 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a10771112617 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771112617) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2310 RUPResearch.KernelBase.u551912243818 a10771112617 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a42983367337 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983367337) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1230 RUPResearch.KernelBase.u551912243818 a42983367337 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a146062582441 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062582441) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2130 RUPResearch.KernelBase.u551911850602 a146062582441 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a558379442857 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379442857) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2310 RUPResearch.KernelBase.u551912243818 a558379442857 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8623622825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false)}

theorem r202 : RobS (insert first (PHP 5 4)) 1 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623622825 a560535333545 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623622825 a8623622825 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a560535333545 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146601581225 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8624147113 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8625719977 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625719977) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551912243818 a8625719977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8632011433 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632011433) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u551912243818 a8632011433 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8757840553 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a9160493737 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160493737) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551912243818 a9160493737 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a10771106473 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a42983361193 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983361193) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551911850602 a42983361193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146062576297 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a558379436713 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a689342251008 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,2),false),((4,3),false)}

def a689342251010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342251016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342251040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342251136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342251520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342253056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342259200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342283776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342382080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342775296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689344348160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689349230720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,2),false),((4,3),false)}

def a689350639616 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689350666880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689375805440 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689476468736 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689780564000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a715246798856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r203 : RobS (insert first (PHP 5 4)) 2 (↑a689342251008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a689342251008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a689342251008 a689342251010 (by decide +kernel) (cube_mono a689342251010 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a689342251008 a689342251010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251010 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a689342251008 a689342251016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251016 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a689342251008 a689342251040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251040 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a689342251008 a689342251136 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251136 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a689342251008 a689342251520 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251520 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a689342251008 a689342253056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342253056 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a689342251008 a689342259200 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342259200 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a689342251008 a689342283776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342283776 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a689342251008 a689342382080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342382080 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689342775296 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342775296 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689344348160 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689344348160 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689350639616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689350639616 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a689342251008 a689375805440 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a689375805440 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689476468736 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a689476468736 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689879121920 ((3,2),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a689342251008 a689342251008 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689342251008 a715246798856 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a715246798856) (by decide +kernel) (transport p5_43012 p4_3021 a551911719530 a715246798856 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a689342251008 a728030642690 ((4,1),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a689342251008 a689342251008 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689342251008 a689342251008 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a586263035904 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false),((4,3),false)}

def a586263035906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263035912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263035936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263036032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263036416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263037952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263044096 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263068672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263166976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586263560192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586265133056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586270015616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,1),false),((4,3),false)}

def a586271424512 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586271451776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586296590336 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586799906816 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a664111423520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r204 : RobS (insert first (PHP 5 4)) 2 (↑a586263035904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a586263035904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a586263035904 a586263035906 (by decide +kernel) (cube_mono a586263035906 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a586263035904 a586263035906 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263035906 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a586263035904 a586263035912 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263035912 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a586263035904 a586263035936 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263035936 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a586263035904 a586263036032 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263036032 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a586263035904 a586263036416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263036416 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a586263035904 a586263037952 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263037952 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a586263035904 a586263044096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263044096 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a586263035904 a586263068672 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263068672 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a586263035904 a586263166976 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263166976 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a586263035904 a586263560192 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263560192 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a586263035904 a586265133056 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a586265133056 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a586263035904 a586271424512 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586271424512 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a586263035904 a586296590336 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a586296590336 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a586263035904 a586397253632 ((3,1),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a586263035904 a586799906816 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a586799906816 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a586263035904 a586263035904 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586263035904 a664111423520 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a664111423520) (by decide +kernel) (transport p5_43012 p4_3012 a551911719530 a664111423520 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a586263035904 a586263035904 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586263035904 a728030642690 ((4,2),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a586263035904 a586263035904 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a560493232128 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,3),false)}

def a560493232130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493234176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493240320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493264896 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493363200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493756416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560495329280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560500211840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,0),false),((4,3),false)}

def a560501620736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501648000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560627449856 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a561030103040 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r205 : RobS (insert first (PHP 5 4)) 2 (↑a560493232128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a560493232128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560493232128 a560493232130 (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560493232128 a560493232130 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a560493232128 a560493232136 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232136 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a560493232128 a560493232160 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232160 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a560493232128 a560493232256 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232256 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a560493232128 a560493232640 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232640 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a560493232128 a560493234176 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493234176 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a560493232128 a560493240320 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493240320 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a560493232128 a560493264896 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493264896 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a560493232128 a560493363200 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493363200 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a560493232128 a560493756416 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493756416 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a560493232128 a560495329280 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560495329280 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a560493232128 a560501620736 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560501620736 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a560493232128 a560526786560 ((3,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a560493232128 a560627449856 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560627449856 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a560493232128 a561030103040 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a561030103040 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560493232128 a664111423520 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a664111423520) (by decide +kernel) (transport p5_43012 p4_3012 a551911719530 a664111423520 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a560493232128 a715246798856 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a715246798856) (by decide +kernel) (transport p5_43012 p4_3021 a551911719530 a715246798856 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a687731638272 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,2),false),((4,3),false)}

def a687731638274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731638280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731638304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731638400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731638784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731640320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731646464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731671040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731769344 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687732162560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733735424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733774880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687740026880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687765192704 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687865856000 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a688981573760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

def a713636186120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r206 : RobS (insert first (PHP 5 4)) 2 (↑a687731638272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687731638272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687731638272 a687731638274 (by decide +kernel) (cube_mono a687731638274 a687733743770 (by decide +kernel) r129))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687731638272 a687731638274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638274 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687731638272 a687731638280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638280 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687731638272 a687731638304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638304 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687731638272 a687731638400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638400 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687731638272 a687731638784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638784 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687731638272 a687731640320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731640320 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687731638272 a687731646464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731646464 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687731638272 a687731671040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731671040 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687731638272 a687731769344 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731769344 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a687731638272 a687732162560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687732162560 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a687731638272 a687733735424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687733735424 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687731638272 a687740026880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687740026880 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a687731638272 a687765192704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687765192704 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687731638272 a687865856000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687865856000 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687731638272 a687731638272 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687731638272 a689879121920 ((3,3),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a687731638272 a713636186120 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713636186120) (by decide +kernel) (transport p5_43012 p4_2031 a551911719530 a713636186120 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687731638272 a726420029954 ((4,1),false) (by decide +kernel) (by decide +kernel) r79)
  · exact Or.inl (branch_weaken a687731638272 a687731638272 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687731638272 a687731638272 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a172335562752 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,1),false),((4,2),false)}

def a172335562754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,1),false),((4,2),false)}

def a172335562760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172335562784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172335562880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172335563264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,1),false),((4,2),false)}

def a172335564800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172335570944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172335595520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172335693824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,1),false),((4,2),false)}

def a172336087040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172337659904 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172337699360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172343951360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172369117184 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

def a174483046400 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a457959309440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r207 : RobS (insert first (PHP 5 4)) 2 (↑a172335562752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a172335562752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a172335562752 a172335562754 (by decide +kernel) (cube_mono a172335562754 a172337668250 (by decide +kernel) r130))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a172335562752 a172335562754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335562754 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a172335562752 a172335562760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335562760 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a172335562752 a172335562784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335562784 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a172335562752 a172335562880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335562880 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a172335562752 a172335563264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335563264 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a172335562752 a172335564800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335564800 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a172335562752 a172335570944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335570944 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a172335562752 a172335595520 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335595520 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a172335562752 a172335693824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335693824 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a172335562752 a172336087040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a172336087040 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a172335562752 a172337659904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172337659904 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a172335562752 a172343951360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a172343951360 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a172335562752 a172369117184 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a172369117184 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a172335562752 a172469780480 ((3,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a172335562752 a172335562752 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172335562752 a174483046400 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a174483046400 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a172335562752 a457959309440 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457959309440) (by decide +kernel) (transport p5_43012 p4_2013 a551911719530 a457959309440 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a172335562752 a172335562752 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172335562752 a172335562752 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172335562752 a726420029954 ((4,3),false) (by decide +kernel) (by decide +kernel) r79)

#print axioms r207

end RUPResearch.KernelDominance6
