import KernelDominance6Node5

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a558390379010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390379018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390379042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390379138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390381058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390387202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390411778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558524596738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558927249922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a560537862658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r96 : RobS (insert first (PHP 5 4)) 1 (↑a558390379010 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a558390379010 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558390379010 a558390379018 (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390379018) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1320 RUPResearch.KernelBase.u551912243818 a558390379018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a558390379018 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390379018) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1320 RUPResearch.KernelBase.u551912243818 a558390379018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390379042 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390379042) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_2310 RUPResearch.KernelBase.u551912243818 a558390379042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390379138 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390379138) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_3120 RUPResearch.KernelBase.u551911850602 a558390379138 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a558390381058 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390381058) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_1320 RUPResearch.KernelBase.u551912243818 a558390381058 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390387202 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390387202) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_2310 RUPResearch.KernelBase.u551912243818 a558390387202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390411778 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390411778) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_3120 RUPResearch.KernelBase.u551911850602 a558390411778 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a558390379010 a558390379010 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a558524596738 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558524596738) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1320 RUPResearch.KernelBase.u551912243818 a558524596738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558927249922 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558927249922) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_2310 RUPResearch.KernelBase.u551912243818 a558927249922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a560537862658 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537862658) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_3120 RUPResearch.KernelBase.u551911850602 a560537862658 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a662006473250 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662006473250) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u689889647210 a662006473250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a713143421450 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((4,1),true) ((4,1),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146073518594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073518602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073518626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073518722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073520642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073526786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073551362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146207736322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a146610389506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a148221002242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r97 : RobS (insert first (PHP 5 4)) 1 (↑a146073518594 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146073518594 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146073518594 a146073518602 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073518602) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1230 RUPResearch.KernelBase.u551912243818 a146073518602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a146073518602 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073518602) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1230 RUPResearch.KernelBase.u551912243818 a146073518602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073518626 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073518626) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_2130 RUPResearch.KernelBase.u551911850602 a146073518626 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073518722 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073518722) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2310 RUPResearch.KernelBase.u551912243818 a146073518722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a146073520642 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073520642) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_1230 RUPResearch.KernelBase.u551912243818 a146073520642 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073526786 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073526786) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_2130 RUPResearch.KernelBase.u551911850602 a146073526786 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073551362 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073551362) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_2310 RUPResearch.KernelBase.u551912243818 a146073551362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a146073518594 a146073518594 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a146207736322 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146207736322) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u551912243818 a146207736322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146610389506 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610389506) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_2130 RUPResearch.KernelBase.u551911850602 a146610389506 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a148221002242 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148221002242) ((3,2),true) ((4,1),true) (good_php_transport p5_24301 p4_2310 RUPResearch.KernelBase.u551912243818 a148221002242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a457458680450 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457458680450) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_1203 RUPResearch.KernelBase.u689889647210 a457458680450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a713143421450 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((4,1),true) ((4,1),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a725883683330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883683338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883683362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883683458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883685378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883691522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883716098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728035394178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,3),true),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r98 : RobS (insert first (PHP 5 4)) 1 (↑a725883683330 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a725883683330 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a725883683330 a725883683338 (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883683338) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1230 RUPResearch.KernelBase.u551911850602 a725883683338 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a725883683330 a725883683330 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883683330 a725883683338 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883683338) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1230 RUPResearch.KernelBase.u551911850602 a725883683338 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a725883683362 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883683362) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_1230 RUPResearch.KernelBase.u551912243818 a725883683362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a725883683458 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883683458) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_1320 RUPResearch.KernelBase.u551912243818 a725883683458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a725883683330 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883683330 a725883685378 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883685378) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_1230 RUPResearch.KernelBase.u551911850602 a725883685378 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a725883691522 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883691522) ((2,3),true) ((3,2),true) (good_php_transport p5_42103 p4_1230 RUPResearch.KernelBase.u551912243818 a725883691522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a725883716098 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883716098) ((2,3),true) ((3,2),true) (good_php_transport p5_42103 p4_1320 RUPResearch.KernelBase.u551912243818 a725883716098 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a725883683330 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883683330 a725883683330 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883683330 a728037491330 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728037491330) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_1203 RUPResearch.KernelBase.u689889647210 a728037491330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a725883683330 a728035394178 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728035394178) ((2,3),true) ((2,3),true) (good_php_transport p5_40123 p4_3210 u561055433322 a728035394178 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a725883683330 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883683330 a726017901058 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017901058) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_1230 RUPResearch.KernelBase.u551911850602 a726017901058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a726420554242 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420554242) ((2,3),true) ((3,3),true) (good_php_transport p5_42301 p4_1230 RUPResearch.KernelBase.u551912243818 a726420554242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883683330 a728031166978 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728031166978) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_1320 RUPResearch.KernelBase.u551912243818 a728031166978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a725883683330 a725883683330 ((4,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883683330 a725883683330 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883683330 a725883683330 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883683330 a725883683330 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a43094771720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43094771722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43094771752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43094771848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43094772232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43094779912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43094804488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43128326152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43631642632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45242255368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r99 : RobS (insert first (PHP 5 4)) 1 (↑a43094771720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a43094771720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a43094771720 a43094771722 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43094771722) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_0231 RUPResearch.KernelBase.u551911850602 a43094771722 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a43094771720 a43094771722 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43094771722) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_0231 RUPResearch.KernelBase.u551911850602 a43094771722 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a43094771720 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43094771720 a43094771752 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43094771752) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_0231 RUPResearch.KernelBase.u551912243818 a43094771752 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a43094771848 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43094771848) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_0321 RUPResearch.KernelBase.u551912243818 a43094771848 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a43094772232 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43094772232) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_0231 RUPResearch.KernelBase.u551911850602 a43094772232 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a43094771720 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43094771720 a43094779912 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43094779912) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_0231 RUPResearch.KernelBase.u551912243818 a43094779912 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a43094804488 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43094804488) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_0321 RUPResearch.KernelBase.u551912243818 a43094804488 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a43094771720 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a43094771720 a43094771720 ((2,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43094771720 a43094771720 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43094771720 a43094771720 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43094771720 a43128326152 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128326152) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_0231 RUPResearch.KernelBase.u551911850602 a43128326152 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a43094771720 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43094771720 a43631642632 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43631642632) ((3,3),true) ((4,2),true) (good_php_transport p5_24301 p4_0231 RUPResearch.KernelBase.u551912243818 a43631642632 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a45242255368 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45242255368) ((3,2),true) ((4,2),true) (good_php_transport p5_24301 p4_0321 RUPResearch.KernelBase.u551912243818 a45242255368 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a43094771720 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43094771720 a43094771720 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43094771720 a457559148680 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457559148680) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u689889647210 a457559148680 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43094771720 a662106941480 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662106941480) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u689889647210 a662106941480 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a42994303490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42994303498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42994303522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42994303618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42994305538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42994311682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42994336258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a43128521218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43531174402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a45141787138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r100 : RobS (insert first (PHP 5 4)) 1 (↑a42994303490 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a42994303490 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42994303490 a42994303498 (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994303498) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1230 RUPResearch.KernelBase.u551911850602 a42994303498 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42994303490 a42994303490 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a42994303498 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994303498) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1230 RUPResearch.KernelBase.u551911850602 a42994303498 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a42994303522 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994303522) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_1230 RUPResearch.KernelBase.u551912243818 a42994303522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a42994303618 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994303618) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_1320 RUPResearch.KernelBase.u551912243818 a42994303618 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a42994303490 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a42994305538 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994305538) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_1230 RUPResearch.KernelBase.u551911850602 a42994305538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a42994311682 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994311682) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_1230 RUPResearch.KernelBase.u551912243818 a42994311682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a42994336258 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994336258) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_1320 RUPResearch.KernelBase.u551912243818 a42994336258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a42994303490 a42994303490 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a42994303490 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a42994303490 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a42994303490 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a42994303490 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a43128521218 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128521218) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u551911850602 a43128521218 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a43531174402 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43531174402) ((3,3),true) ((4,2),true) (good_php_transport p5_24301 p4_1230 RUPResearch.KernelBase.u551912243818 a43531174402 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a45141787138 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45141787138) ((3,2),true) ((4,2),true) (good_php_transport p5_24301 p4_1320 RUPResearch.KernelBase.u551912243818 a45141787138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a42994303490 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a42994303490 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42994303490 a457458680450 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457458680450) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_1203 RUPResearch.KernelBase.u689889647210 a457458680450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42994303490 a662006473250 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662006473250) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u689889647210 a662006473250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a37147379720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37147379722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37147379752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37147379848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37147380232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37147387912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37147412488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

theorem r101 : RobS (insert first (PHP 5 4)) 1 (↑a37147379720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a37147379720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a37147379720 a37147379722 (by decide +kernel) (good_php_insert_witness (C := first) (U := a37147379722) ((2,3),true) ((4,2),true) (good_php_transport p5_30214 p4_0231 RUPResearch.KernelBase.u551912243818 a37147379722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a37147379720 a37147379722 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37147379722) ((2,3),true) ((4,2),true) (good_php_transport p5_30214 p4_0231 RUPResearch.KernelBase.u551912243818 a37147379722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a37147379720 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37147379720 a37147379752 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37147379752) ((2,3),true) ((4,2),true) (good_php_transport p5_30214 p4_2031 RUPResearch.KernelBase.u551911850602 a37147379752 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a37147379848 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37147379848) ((2,3),true) ((4,2),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u551912243818 a37147379848 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a37147380232 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37147380232) ((2,3),true) ((4,2),true) (good_php_transport p5_31204 p4_0231 RUPResearch.KernelBase.u551912243818 a37147380232 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a37147379720 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37147379720 a37147387912 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37147387912) ((2,3),true) ((4,2),true) (good_php_transport p5_31204 p4_2031 RUPResearch.KernelBase.u551911850602 a37147387912 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a37147412488 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37147412488) ((2,3),true) ((4,2),true) (good_php_transport p5_32104 p4_2301 RUPResearch.KernelBase.u551912243818 a37147412488 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a586907551880 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586907551880) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u689889647210 a586907551880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a37147379720 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37147379720 a37147379720 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37147379720 a45745768970 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,2),true) ((4,3),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a37147379720 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a37147379720 a37147379720 ((3,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37147379720 a37147379720 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37147379720 a37147379720 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37147379720 a45737314312 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45737314312) ((2,3),true) ((4,2),true) (good_php_transport p5_34201 p4_0231 RUPResearch.KernelBase.u551912243818 a45737314312 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a37147379720 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37147379720 a174586333192 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586333192) ((2,3),true) ((4,3),true) (good_php_transport p5_32401 p4_2031 RUPResearch.KernelBase.u551911850602 a174586333192 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37147379720 a586903193608 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586903193608) ((2,3),true) ((4,2),true) (good_php_transport p5_32401 p4_2301 RUPResearch.KernelBase.u551912243818 a586903193608 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a138120142880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138120142882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138120142888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138120143008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138120143392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138120144928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138120175648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

theorem r102 : RobS (insert first (PHP 5 4)) 1 (↑a138120142880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a138120142880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138120142880 a138120142882 (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120142882) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551912243818 a138120142882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138120142880 a138120142882 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120142882) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551912243818 a138120142882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a138120142888 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120142888) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_1032 RUPResearch.KernelBase.u551911850602 a138120142888 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a138120142880 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138120142880 a138120143008 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120143008) ((3,3),true) ((4,1),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u551912243818 a138120143008 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a138120143392 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120143392) ((3,3),true) ((4,1),true) (good_php_transport p5_21304 p4_0132 RUPResearch.KernelBase.u551912243818 a138120143392 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a138120144928 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120144928) ((3,3),true) ((4,1),true) (good_php_transport p5_21304 p4_1032 RUPResearch.KernelBase.u551911850602 a138120144928 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a138120142880 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138120142880 a138120175648 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120175648) ((3,3),true) ((4,1),true) (good_php_transport p5_23104 p4_1302 RUPResearch.KernelBase.u551912243818 a138120175648 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a138120142880 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138120142880 a138120142880 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a138120142880 a138120142880 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138120142880 a138120142880 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138120142880 a688983285920 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a138120142880 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138120142880 a138120142880 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138120142880 a148874338850 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((4,1),true) ((4,3),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a146710077472 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146710077472) ((3,3),true) ((4,1),true) (good_php_transport p5_24301 p4_0132 RUPResearch.KernelBase.u551912243818 a146710077472 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a172479881248 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479881248) ((3,3),true) ((4,3),true) (good_php_transport p5_23401 p4_1032 RUPResearch.KernelBase.u551911850602 a172479881248 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138120142880 a138120142880 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138120142880 a687875956768 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687875956768) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u551912243818 a687875956768 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a36652320776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652320778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652320808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652320904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652321288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652328968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652353544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

theorem r103 : RobS (insert first (PHP 5 4)) 1 (↑a36652320776 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a36652320776 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36652320776 a36652320778 (by decide +kernel) (good_php_insert_witness (C := first) (U := a36652320778) ((3,2),true) ((4,2),true) (good_php_transport p5_20314 p4_0321 RUPResearch.KernelBase.u551912243818 a36652320778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36652320776 a36652320778 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36652320778) ((3,2),true) ((4,2),true) (good_php_transport p5_20314 p4_0321 RUPResearch.KernelBase.u551912243818 a36652320778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652320776 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36652320776 a36652320808 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36652320808) ((3,2),true) ((4,2),true) (good_php_transport p5_20314 p4_2301 RUPResearch.KernelBase.u551912243818 a36652320808 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652320904 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36652320904) ((3,2),true) ((4,2),true) (good_php_transport p5_20314 p4_3021 RUPResearch.KernelBase.u551911850602 a36652320904 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652321288 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36652321288) ((3,2),true) ((4,2),true) (good_php_transport p5_21304 p4_0321 RUPResearch.KernelBase.u551912243818 a36652321288 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652320776 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36652320776 a36652328968 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36652328968) ((3,2),true) ((4,2),true) (good_php_transport p5_21304 p4_2301 RUPResearch.KernelBase.u551912243818 a36652328968 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652353544 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36652353544) ((3,2),true) ((4,2),true) (good_php_transport p5_21304 p4_3021 RUPResearch.KernelBase.u551911850602 a36652353544 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652320776 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a36652320776 a36652320776 ((2,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36652320776 a36652320776 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36652320776 a36652320776 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36652320776 a174393272360 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652320776 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36652320776 a45795904010 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,2),true) ((4,3),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652320776 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36652320776 a45242255368 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45242255368) ((3,2),true) ((4,2),true) (good_php_transport p5_24301 p4_0321 RUPResearch.KernelBase.u551912243818 a45242255368 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a36652320776 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36652320776 a174091274248 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174091274248) ((3,2),true) ((4,3),true) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u551912243818 a174091274248 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36652320776 a586408134664 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408134664) ((3,2),true) ((4,2),true) (good_php_transport p5_23401 p4_3021 RUPResearch.KernelBase.u551911850602 a586408134664 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a35041708040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041708042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041708072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041708168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041708552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041716232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041740808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

theorem r104 : RobS (insert first (PHP 5 4)) 1 (↑a35041708040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a35041708040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35041708040 a35041708042 (by decide +kernel) (good_php_insert_witness (C := first) (U := a35041708042) ((3,3),true) ((4,2),true) (good_php_transport p5_20314 p4_0231 RUPResearch.KernelBase.u551912243818 a35041708042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35041708040 a35041708042 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35041708042) ((3,3),true) ((4,2),true) (good_php_transport p5_20314 p4_0231 RUPResearch.KernelBase.u551912243818 a35041708042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a35041708040 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35041708040 a35041708072 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35041708072) ((3,3),true) ((4,2),true) (good_php_transport p5_20314 p4_2031 RUPResearch.KernelBase.u551911850602 a35041708072 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a35041708168 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35041708168) ((3,3),true) ((4,2),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u551912243818 a35041708168 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a35041708552 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35041708552) ((3,3),true) ((4,2),true) (good_php_transport p5_21304 p4_0231 RUPResearch.KernelBase.u551912243818 a35041708552 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a35041708040 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35041708040 a35041716232 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35041716232) ((3,3),true) ((4,2),true) (good_php_transport p5_21304 p4_2031 RUPResearch.KernelBase.u551911850602 a35041716232 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a35041740808 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35041740808) ((3,3),true) ((4,2),true) (good_php_transport p5_23104 p4_2301 RUPResearch.KernelBase.u551912243818 a35041740808 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a35041708040 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a35041708040 a35041708040 ((2,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35041708040 a35041708040 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35041708040 a35041708040 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35041708040 a585904851080 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585904851080) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0213 RUPResearch.KernelBase.u689889647210 a585904851080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a35041708040 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35041708040 a35041708040 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35041708040 a45795904010 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,2),true) ((4,3),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a43631642632 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43631642632) ((3,3),true) ((4,2),true) (good_php_transport p5_24301 p4_0231 RUPResearch.KernelBase.u551912243818 a43631642632 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a35041708040 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35041708040 a172480661512 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480661512) ((3,3),true) ((4,3),true) (good_php_transport p5_23401 p4_2031 RUPResearch.KernelBase.u551911850602 a172480661512 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35041708040 a584797521928 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584797521928) ((3,3),true) ((4,2),true) (good_php_transport p5_23401 p4_2301 RUPResearch.KernelBase.u551912243818 a584797521928 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a37145413640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145413642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145413672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145413768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145414152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145421832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145446408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a586905454728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,3),true),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r105 : RobS (insert first (PHP 5 4)) 1 (↑a37145413640 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a37145413640 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a37145413640 a37145413642 (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145413642) ((2,3),true) ((4,2),true) (good_php_transport p5_30214 p4_0231 RUPResearch.KernelBase.u551911850602 a37145413642 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a37145413640 a37145413642 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145413642) ((2,3),true) ((4,2),true) (good_php_transport p5_30214 p4_0231 RUPResearch.KernelBase.u551911850602 a37145413642 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a37145413640 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145413640 a37145413672 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145413672) ((2,3),true) ((4,2),true) (good_php_transport p5_32014 p4_0231 RUPResearch.KernelBase.u551912243818 a37145413672 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a37145413768 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145413768) ((2,3),true) ((4,2),true) (good_php_transport p5_32014 p4_0321 RUPResearch.KernelBase.u551912243818 a37145413768 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a37145414152 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145414152) ((2,3),true) ((4,2),true) (good_php_transport p5_31204 p4_0231 RUPResearch.KernelBase.u551911850602 a37145414152 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a37145413640 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145413640 a37145421832 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145421832) ((2,3),true) ((4,2),true) (good_php_transport p5_32104 p4_0231 RUPResearch.KernelBase.u551912243818 a37145421832 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a37145446408 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145446408) ((2,3),true) ((4,2),true) (good_php_transport p5_32104 p4_0321 RUPResearch.KernelBase.u551912243818 a37145446408 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a37145413640 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145413640 a37145413640 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145413640 a586907551880 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586907551880) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u689889647210 a586907551880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a37145413640 a586905454728 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586905454728) ((2,3),true) ((2,3),true) (good_php_transport p5_30124 p4_3201 u561055433322 a586905454728 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a37145413640 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a37145413640 a37145413640 ((3,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145413640 a37145413640 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145413640 a37145413640 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145413640 a45735348232 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348232) ((2,3),true) ((4,2),true) (good_php_transport p5_32401 p4_0231 RUPResearch.KernelBase.u551911850602 a45735348232 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a37145413640 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145413640 a174584367112 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584367112) ((2,3),true) ((4,3),true) (good_php_transport p5_32401 p4_0231 RUPResearch.KernelBase.u551912243818 a174584367112 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145413640 a586901227528 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901227528) ((2,3),true) ((4,2),true) (good_php_transport p5_32401 p4_0321 RUPResearch.KernelBase.u551912243818 a586901227528 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a138019479584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019479586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019479592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019479712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019480096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019481632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019512352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a688849068192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

theorem r106 : RobS (insert first (PHP 5 4)) 1 (↑a138019479584 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a138019479584 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138019479584 a138019479586 (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479586) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551911850602 a138019479586 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138019479584 a138019479586 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479586) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551911850602 a138019479586 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479592 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479592) ((3,3),true) ((4,1),true) (good_php_transport p5_23014 p4_0132 RUPResearch.KernelBase.u551912243818 a138019479592 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019479712 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479712) ((3,3),true) ((4,1),true) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u551912243818 a138019479712 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019480096 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019480096) ((3,3),true) ((4,1),true) (good_php_transport p5_21304 p4_0132 RUPResearch.KernelBase.u551911850602 a138019480096 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019481632 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019481632) ((3,3),true) ((4,1),true) (good_php_transport p5_23104 p4_0132 RUPResearch.KernelBase.u551912243818 a138019481632 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019512352 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019512352) ((3,3),true) ((4,1),true) (good_php_transport p5_23104 p4_0312 RUPResearch.KernelBase.u551912243818 a138019512352 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a138019479584 a138019479584 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a688983285920 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a138019479584 a688849068192 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688849068192) ((3,3),true) ((3,3),true) (good_php_transport p5_20134 p4_3102 u561055433322 a688849068192 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a146609414176 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414176) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u551911850602 a146609414176 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a172379217952 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172379217952) ((3,3),true) ((4,3),true) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u551912243818 a172379217952 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a687775293472 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687775293472) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u551912243818 a687775293472 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a34538391560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538391562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538391592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538391688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538392072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538399752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538424328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

theorem r107 : RobS (insert first (PHP 5 4)) 1 (↑a34538391560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34538391560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34538391560 a34538391562 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34538391562) ((3,2),true) ((3,3),true) (good_php_transport p5_20314 p4_0231 RUPResearch.KernelBase.u551911850602 a34538391562 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34538391560 a34538391562 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34538391562) ((3,2),true) ((3,3),true) (good_php_transport p5_20314 p4_0231 RUPResearch.KernelBase.u551911850602 a34538391562 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a34538391560 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34538391560 a34538391592 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34538391592) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_0231 RUPResearch.KernelBase.u551912243818 a34538391592 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a34538391688 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34538391688) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_0321 RUPResearch.KernelBase.u551912243818 a34538391688 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a34538392072 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34538392072) ((3,2),true) ((3,3),true) (good_php_transport p5_21304 p4_0231 RUPResearch.KernelBase.u551911850602 a34538392072 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a34538391560 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34538391560 a34538399752 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34538399752) ((3,2),true) ((3,3),true) (good_php_transport p5_23104 p4_0231 RUPResearch.KernelBase.u551912243818 a34538399752 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a34538424328 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34538424328) ((3,2),true) ((3,3),true) (good_php_transport p5_23104 p4_0321 RUPResearch.KernelBase.u551912243818 a34538424328 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a34538391560 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a34538391560 a34538391560 ((2,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34538391560 a34538391560 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34538391560 a34538391560 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34538391560 a34538391560 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34538391560 a34538391560 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34538391560 a585904851080 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585904851080) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0213 RUPResearch.KernelBase.u689889647210 a585904851080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a174393272360 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a43128326152 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128326152) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_0231 RUPResearch.KernelBase.u551911850602 a43128326152 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a34538391560 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34538391560 a171977345032 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171977345032) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_0231 RUPResearch.KernelBase.u551912243818 a171977345032 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34538391560 a584294205448 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584294205448) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_0321 RUPResearch.KernelBase.u551912243818 a584294205448 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a11427512834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427514882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427521026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427545602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r108 : RobS (insert first (PHP 5 4)) 1 (↑a11427512834 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11427512834 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11427512834 a11427512842 (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512842) ((2,3),true) ((4,1),true) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551912243818 a11427512842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512842 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512842) ((2,3),true) ((4,1),true) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551912243818 a11427512842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512866 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512866) ((2,3),true) ((4,1),true) (good_php_transport p5_30214 p4_2130 RUPResearch.KernelBase.u551911850602 a11427512866 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512962 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512962) ((2,3),true) ((4,1),true) (good_php_transport p5_32014 p4_2310 RUPResearch.KernelBase.u551912243818 a11427512962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427514882 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427514882) ((2,3),true) ((4,1),true) (good_php_transport p5_31204 p4_1230 RUPResearch.KernelBase.u551912243818 a11427514882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427521026 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427521026) ((2,3),true) ((4,1),true) (good_php_transport p5_31204 p4_2130 RUPResearch.KernelBase.u551911850602 a11427521026 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427545602 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427545602) ((2,3),true) ((4,1),true) (good_php_transport p5_32104 p4_2310 RUPResearch.KernelBase.u551912243818 a11427545602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a561188078210 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561188078210) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u689889647210 a561188078210 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a45795904010 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,2),true) ((4,3),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11427512834 a11427512834 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a45787251202 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45787251202) ((2,3),true) ((4,2),true) (good_php_transport p5_34201 p4_1230 RUPResearch.KernelBase.u551912243818 a45787251202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a148866466306 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866466306) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_2130 RUPResearch.KernelBase.u551911850602 a148866466306 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a561183326722 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561183326722) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_2310 RUPResearch.KernelBase.u551912243818 a561183326722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a11425939970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425939978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425940002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425940098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425942018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425948162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425972738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r109 : RobS (insert first (PHP 5 4)) 1 (↑a11425939970 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11425939970 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425939970 a11425939978 (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425939978) ((2,3),true) ((4,1),true) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551911850602 a11425939978 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425939970 a11425939970 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a11425939978 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425939978) ((2,3),true) ((4,1),true) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551911850602 a11425939978 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a11425940002 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425940002) ((2,3),true) ((4,1),true) (good_php_transport p5_32014 p4_1230 RUPResearch.KernelBase.u551912243818 a11425940002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a11425940098 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425940098) ((2,3),true) ((4,1),true) (good_php_transport p5_32014 p4_1320 RUPResearch.KernelBase.u551912243818 a11425940098 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a11425939970 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a11425942018 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425942018) ((2,3),true) ((4,1),true) (good_php_transport p5_31204 p4_1230 RUPResearch.KernelBase.u551911850602 a11425942018 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a11425948162 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425948162) ((2,3),true) ((4,1),true) (good_php_transport p5_32104 p4_1230 RUPResearch.KernelBase.u551912243818 a11425948162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a11425972738 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425972738) ((2,3),true) ((4,1),true) (good_php_transport p5_32104 p4_1320 RUPResearch.KernelBase.u551912243818 a11425972738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a11425939970 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a11425939970 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a561188078210 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561188078210) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u689889647210 a561188078210 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a148874338850 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((4,1),true) ((4,3),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11425939970 a11425939970 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a11425939970 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a11425939970 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a11425939970 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a11425939970 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425939970 a45785678338 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785678338) ((2,3),true) ((4,2),true) (good_php_transport p5_32401 p4_1230 RUPResearch.KernelBase.u551911850602 a45785678338 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a148864893442 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864893442) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_1230 RUPResearch.KernelBase.u551912243818 a148864893442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425939970 a561181753858 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181753858) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_1320 RUPResearch.KernelBase.u551912243818 a561181753858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a10782048770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782050818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782056962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782081538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

theorem r110 : RobS (insert first (PHP 5 4)) 1 (↑a10782048770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10782048770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10782048770 a10782048778 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048778) ((3,2),true) ((4,1),true) (good_php_transport p5_20314 p4_1320 RUPResearch.KernelBase.u551912243818 a10782048778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048778 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048778) ((3,2),true) ((4,1),true) (good_php_transport p5_20314 p4_1320 RUPResearch.KernelBase.u551912243818 a10782048778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048802 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048802) ((3,2),true) ((4,1),true) (good_php_transport p5_20314 p4_2310 RUPResearch.KernelBase.u551912243818 a10782048802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048898 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048898) ((3,2),true) ((4,1),true) (good_php_transport p5_20314 p4_3120 RUPResearch.KernelBase.u551911850602 a10782048898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782050818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782050818) ((3,2),true) ((4,1),true) (good_php_transport p5_21304 p4_1320 RUPResearch.KernelBase.u551912243818 a10782050818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782056962 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782056962) ((3,2),true) ((4,1),true) (good_php_transport p5_21304 p4_2310 RUPResearch.KernelBase.u551912243818 a10782056962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782081538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782081538) ((3,2),true) ((4,1),true) (good_php_transport p5_21304 p4_3120 RUPResearch.KernelBase.u551911850602 a10782081538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a10782048770 a10782048770 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a148623663650 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a45745768970 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,2),true) ((4,3),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a45141787138 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45141787138) ((3,2),true) ((4,2),true) (good_php_transport p5_24301 p4_1320 RUPResearch.KernelBase.u551912243818 a45141787138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a148221002242 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148221002242) ((3,2),true) ((4,1),true) (good_php_transport p5_24301 p4_2310 RUPResearch.KernelBase.u551912243818 a148221002242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a560537862658 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537862658) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_3120 RUPResearch.KernelBase.u551911850602 a560537862658 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a9171436034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171436042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171436066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171436162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171438082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171444226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171468802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

theorem r111 : RobS (insert first (PHP 5 4)) 1 (↑a9171436034 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9171436034 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9171436034 a9171436042 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436042) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551912243818 a9171436042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436042 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436042) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551912243818 a9171436042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436066 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436066) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_2130 RUPResearch.KernelBase.u551911850602 a9171436066 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436162 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436162) ((3,3),true) ((4,1),true) (good_php_transport p5_23014 p4_2310 RUPResearch.KernelBase.u551912243818 a9171436162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171438082 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171438082) ((3,3),true) ((4,1),true) (good_php_transport p5_21304 p4_1230 RUPResearch.KernelBase.u551912243818 a9171438082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171444226 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171444226) ((3,3),true) ((4,1),true) (good_php_transport p5_21304 p4_2130 RUPResearch.KernelBase.u551911850602 a9171444226 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171468802 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171468802) ((3,3),true) ((4,1),true) (good_php_transport p5_23104 p4_2310 RUPResearch.KernelBase.u551912243818 a9171468802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a9171436034 a9171436034 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a560135242370 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560135242370) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u689889647210 a560135242370 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a45745768970 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,2),true) ((4,3),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a43531174402 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43531174402) ((3,3),true) ((4,2),true) (good_php_transport p5_24301 p4_1230 RUPResearch.KernelBase.u551912243818 a43531174402 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a146610389506 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610389506) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_2130 RUPResearch.KernelBase.u551911850602 a146610389506 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a558927249922 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558927249922) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_2310 RUPResearch.KernelBase.u551912243818 a558927249922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

#print axioms r111

end RUPResearch.KernelDominance6
