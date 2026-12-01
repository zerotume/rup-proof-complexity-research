import KernelDominance7Node4

namespace RUPResearch.KernelDominance7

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

def a43128521218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a146207736322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a558524596738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

theorem r80 : RobS (insert first (PHP 5 4)) 1 (↑a8768782850 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a8768782850 a43128521218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128521218) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u551911850602 a43128521218 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a146207736322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146207736322) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u551912243818 a146207736322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a558524596738 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558524596738) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1320 RUPResearch.KernelBase.u551912243818 a558524596738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a11427512834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427514882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427521026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427545602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45787251202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r81 : RobS (insert first (PHP 5 4)) 1 (↑a11427512834 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11427512834 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11427512834 a11427512842 (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512842) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551912243818 a11427512842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512842 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512842) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551912243818 a11427512842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512866 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512866) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_2130 RUPResearch.KernelBase.u551911850602 a11427512866 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512962 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512962) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_2310 RUPResearch.KernelBase.u551912243818 a11427512962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427514882 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427514882) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_1230 RUPResearch.KernelBase.u551912243818 a11427514882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427521026 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427521026) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_2130 RUPResearch.KernelBase.u551911850602 a11427521026 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427545602 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427545602) ((2,3),true) ((4,1),false) (good_php_transport p5_32104 p4_2310 RUPResearch.KernelBase.u551912243818 a11427545602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a561188078210 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561188078210) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u689889647210 a561188078210 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a45795904010 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,1),false) ((4,1),false) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11427512834 a11427512834 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a11427512834 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11427512834 a45787251202 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45787251202) ((4,1),false) ((4,1),false) (good_php_transport p5_34201 p4_1230 RUPResearch.KernelBase.u551912243818 a45787251202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a148866466306 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866466306) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_2130 RUPResearch.KernelBase.u551911850602 a148866466306 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11427512834 a561183326722 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561183326722) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_2310 RUPResearch.KernelBase.u551912243818 a561183326722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a138019479584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019479586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019479592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019479712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019480096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019481632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019512352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a172379217952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r82 : RobS (insert first (PHP 5 4)) 1 (↑a138019479584 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a138019479584 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138019479584 a138019479586 (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479586) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551911850602 a138019479586 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138019479584 a138019479586 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479586) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551911850602 a138019479586 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479592 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479592) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_0132 RUPResearch.KernelBase.u551912243818 a138019479592 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019479712 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479712) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u551912243818 a138019479712 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019480096 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019480096) ((3,3),true) ((4,1),false) (good_php_transport p5_21304 p4_0132 RUPResearch.KernelBase.u551911850602 a138019480096 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019481632 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019481632) ((3,3),true) ((4,1),false) (good_php_transport p5_23104 p4_0132 RUPResearch.KernelBase.u551912243818 a138019481632 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019512352 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019512352) ((3,3),true) ((4,1),false) (good_php_transport p5_23104 p4_0312 RUPResearch.KernelBase.u551912243818 a138019512352 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a138019479584 a138019479584 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a688983285920 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a174593812520 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174593812520) ((4,1),false) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u689889647210 a174593812520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a146609414176 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414176) ((3,3),true) ((4,1),false) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u551911850602 a146609414176 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a172379217952 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172379217952) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u551912243818 a172379217952 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138019479584 a138019479584 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138019479584 a687775293472 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687775293472) ((3,3),true) ((4,1),false) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u551912243818 a687775293472 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a10782048770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782050818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782056962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782081538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a45141787138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a148221002242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a560537862658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r83 : RobS (insert first (PHP 5 4)) 1 (↑a10782048770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10782048770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10782048770 a10782048778 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048778) ((3,2),true) ((4,1),false) (good_php_transport p5_20314 p4_1320 RUPResearch.KernelBase.u551912243818 a10782048778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048778 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048778) ((3,2),true) ((4,1),false) (good_php_transport p5_20314 p4_1320 RUPResearch.KernelBase.u551912243818 a10782048778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048802 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048802) ((3,2),true) ((4,1),false) (good_php_transport p5_20314 p4_2310 RUPResearch.KernelBase.u551912243818 a10782048802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048898 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048898) ((3,2),true) ((4,1),false) (good_php_transport p5_20314 p4_3120 RUPResearch.KernelBase.u551911850602 a10782048898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782050818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782050818) ((3,2),true) ((4,1),false) (good_php_transport p5_21304 p4_1320 RUPResearch.KernelBase.u551912243818 a10782050818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782056962 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782056962) ((3,2),true) ((4,1),false) (good_php_transport p5_21304 p4_2310 RUPResearch.KernelBase.u551912243818 a10782056962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782081538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782081538) ((3,2),true) ((4,1),false) (good_php_transport p5_21304 p4_3120 RUPResearch.KernelBase.u551911850602 a10782081538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a10782048770 a10782048770 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a148623663650 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a45745768970 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,1),false) ((4,1),false) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a45141787138 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45141787138) ((4,1),false) ((4,1),false) (good_php_transport p5_24301 p4_1320 RUPResearch.KernelBase.u551912243818 a45141787138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a148221002242 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148221002242) ((3,2),true) ((4,1),false) (good_php_transport p5_24301 p4_2310 RUPResearch.KernelBase.u551912243818 a148221002242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a560537862658 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537862658) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_3120 RUPResearch.KernelBase.u551911850602 a560537862658 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a9171436034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171436042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171436066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171436162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171438082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171444226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9171468802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a43531174402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a146610389506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a558927249922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r84 : RobS (insert first (PHP 5 4)) 1 (↑a9171436034 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9171436034 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9171436034 a9171436042 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436042) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551912243818 a9171436042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436042 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436042) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551912243818 a9171436042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436066 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436066) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_2130 RUPResearch.KernelBase.u551911850602 a9171436066 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436162 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436162) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_2310 RUPResearch.KernelBase.u551912243818 a9171436162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171438082 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171438082) ((3,3),true) ((4,1),false) (good_php_transport p5_21304 p4_1230 RUPResearch.KernelBase.u551912243818 a9171438082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171444226 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171444226) ((3,3),true) ((4,1),false) (good_php_transport p5_21304 p4_2130 RUPResearch.KernelBase.u551911850602 a9171444226 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171468802 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171468802) ((3,3),true) ((4,1),false) (good_php_transport p5_23104 p4_2310 RUPResearch.KernelBase.u551912243818 a9171468802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a9171436034 a9171436034 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a560135242370 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560135242370) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u689889647210 a560135242370 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a45745768970 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,1),false) ((4,1),false) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a9171436034 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9171436034 a43531174402 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43531174402) ((4,1),false) ((4,1),false) (good_php_transport p5_24301 p4_1230 RUPResearch.KernelBase.u551912243818 a43531174402 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a146610389506 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610389506) ((3,3),true) ((4,1),false) (good_php_transport p5_23401 p4_2130 RUPResearch.KernelBase.u551911850602 a146610389506 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9171436034 a558927249922 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558927249922) ((3,3),true) ((4,1),false) (good_php_transport p5_23401 p4_2310 RUPResearch.KernelBase.u551912243818 a558927249922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a713107703816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713107703818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713107703848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713107703944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713107704328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713107712008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713107736584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713141324298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a714181478536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),true),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r85 : RobS (insert first (PHP 5 4)) 1 (↑a713107703816 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a713107703816 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a713107703816 a713107703818 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107703818) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_0321 RUPResearch.KernelBase.u551912243818 a713107703818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a713107703816 a713107703818 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107703818) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_0321 RUPResearch.KernelBase.u551912243818 a713107703818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107703816 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713107703816 a713107703848 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107703848) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_2301 RUPResearch.KernelBase.u551912243818 a713107703848 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107703944 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107703944) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_3021 RUPResearch.KernelBase.u551911850602 a713107703944 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107704328 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107704328) ((3,2),true) ((3,3),true) (good_php_transport p5_41203 p4_0321 RUPResearch.KernelBase.u551912243818 a713107704328 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107703816 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713107703816 a713107712008 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107712008) ((3,2),true) ((3,3),true) (good_php_transport p5_41203 p4_2301 RUPResearch.KernelBase.u551912243818 a713107712008 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107736584 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107736584) ((3,2),true) ((3,3),true) (good_php_transport p5_41203 p4_3021 RUPResearch.KernelBase.u551911850602 a713107736584 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a713107703816 a713141324298 ((2,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713141324298) ((3,2),true) ((3,3),true) (good_php_transport p5_40123 p4_0231 u561055433322 a713141324298 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107703816 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713107703816 a713143421450 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107703816 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713107703816 a713141258248 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713141258248) ((3,2),true) ((3,3),true) (good_php_transport p5_43201 p4_0321 RUPResearch.KernelBase.u551912243818 a713141258248 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107703816 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713107703816 a714718349448 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a714718349448) ((3,3),true) ((3,3),true) (good_php_transport p5_40132 p4_3021 u561055433322 a714718349448 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inr (branch_weaken a713107703816 a714181478536 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a714181478536) ((3,3),true) ((3,3),true) (good_php_transport p5_40123 p4_0231 u621170172010 a714181478536 (by decide +kernel) good621170172010) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713107703816 a713107703816 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a713107703816 a713107703816 ((4,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713107703816 a713107703816 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713107703816 a713107703816 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a45793542658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793542666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793542690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793542786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793544706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793550850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793575426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793806858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a320671482498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,3),true)}

theorem r86 : RobS (insert first (PHP 5 4)) 1 (↑a45793542658 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a45793542658 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a45793542658 a45793542666 (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542666) ((4,1),false) ((4,1),false) (good_php_transport p5_01432 p4_2301 u174392877216 a45793542666 (by decide +kernel) good174392877216) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45793542658 a45793542666 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542666) ((4,1),false) ((4,1),false) (good_php_transport p5_01432 p4_2301 u174392877216 a45793542666 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45793542658 a45793542690 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542690) ((4,1),false) ((4,1),false) (good_php_transport p5_41230 p4_1203 u174392877090 a45793542690 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45793542658 a45793542786 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542786) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_2103 u174392877216 a45793542786 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45793542658 a45793544706 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793544706) ((4,1),false) ((4,1),false) (good_php_transport p5_10432 p4_2301 u174392877216 a45793544706 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45793542658 a45793550850 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793550850) ((4,1),false) ((4,1),false) (good_php_transport p5_40231 p4_1203 u174392877090 a45793550850 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45793542658 a45793575426 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793575426) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_2103 u174392877216 a45793575426 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a45793542658 a45793806858 ((2,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793806858) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_1230 u561055433322 a45793806858 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45793542658 a45795904010 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,1),false) ((4,1),false) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a45793542658 a45793542658 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45793542658 a45793542658 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45793542658 a458110435970 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458110435970) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u689889647210 a458110435970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a45793542658 a320671482498 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a320671482498) ((4,1),false) ((4,1),false) (good_php_transport p5_30142 p4_3210 u561055433322 a320671482498 (by decide +kernel) good561055433322) (by decide +kernel)))

def a174493147168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174493147170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174493147176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174493147296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174493147680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174493149216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174493179936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174560258088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a449371087008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r87 : RobS (insert first (PHP 5 4)) 1 (↑a174493147168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a174493147168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a174493147168 a174493147170 (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493147170) ((4,1),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 u174392877090 a174493147170 (by decide +kernel) good174392877090) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a174493147168 a174493147170 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493147170) ((4,1),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 u174392877090 a174493147170 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174493147168 a174493147176 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493147176) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_0321 u174392877216 a174493147176 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174493147168 a174493147296 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493147296) ((4,1),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 u174392877216 a174493147296 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174493147168 a174493147680 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493147680) ((4,1),false) ((4,1),false) (good_php_transport p5_10324 p4_0123 u174392877090 a174493147680 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174493147168 a174493149216 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493149216) ((4,1),false) ((4,1),false) (good_php_transport p5_10423 p4_0321 u174392877216 a174493149216 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174493147168 a174493179936 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493179936) ((4,1),false) ((4,1),false) (good_php_transport p5_10324 p4_0123 u174392877216 a174493179936 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a174493147168 a174493147168 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174493147168 a174593812520 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174593812520) ((4,1),false) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u689889647210 a174593812520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a174493147168 a174560258088 ((3,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174560258088) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_1032 u561055433322 a174560258088 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174493147168 a457961021600 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961021600) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_0123 RUPResearch.KernelBase.u689889647210 a457961021600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174493147168 a174493147168 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a174493147168 a449371087008 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a449371087008) ((4,1),false) ((4,1),false) (good_php_transport p5_20143 p4_3012 u561055433322 a449371087008 (by decide +kernel) good561055433322) (by decide +kernel)))

def a713101412360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713101412362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713101412392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713101412488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713101412872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713101420552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713101445128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r88 : RobS (insert first (PHP 5 4)) 1 (↑a713101412360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a713101412360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a713101412360 a713101412362 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101412362) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0231 RUPResearch.KernelBase.u551912243818 a713101412362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a713101412360 a713101412362 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101412362) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0231 RUPResearch.KernelBase.u551912243818 a713101412362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713101412360 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713101412360 a713101412392 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101412392) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_2031 RUPResearch.KernelBase.u551911850602 a713101412392 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713101412488 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101412488) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u551912243818 a713101412488 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713101412872 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101412872) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_0231 RUPResearch.KernelBase.u551912243818 a713101412872 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713101412360 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713101412360 a713101420552 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101420552) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_2031 RUPResearch.KernelBase.u551911850602 a713101420552 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713101445128 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101445128) ((2,3),true) ((3,2),true) (good_php_transport p5_42103 p4_2301 RUPResearch.KernelBase.u551912243818 a713101445128 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a715253254280 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715253254280) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u689889647210 a715253254280 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713101412360 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713101412360 a713101412360 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713101412360 a713143421450 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713134966792 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713134966792) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_0231 RUPResearch.KernelBase.u551912243818 a713134966792 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713101412360 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713101412360 a713638283272 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638283272) ((2,3),true) ((3,3),true) (good_php_transport p5_42301 p4_2031 RUPResearch.KernelBase.u551911850602 a713638283272 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a715248896008 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715248896008) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_2301 RUPResearch.KernelBase.u551912243818 a715248896008 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713101412360 a713101412360 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a713101412360 a713101412360 ((4,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713101412360 a713101412360 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713101412360 a713101412360 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558390379010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390379018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390379042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390379138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390381058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390387202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390411778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a662006473250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r89 : RobS (insert first (PHP 5 4)) 1 (↑a558390379010 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a558390379010 a558927249922 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558927249922) ((3,3),true) ((4,1),false) (good_php_transport p5_23401 p4_2310 RUPResearch.KernelBase.u551912243818 a558927249922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a560537862658 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537862658) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_3120 RUPResearch.KernelBase.u551911850602 a560537862658 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558390379010 a662006473250 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662006473250) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u689889647210 a662006473250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a713143421450 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558390379010 a558390379010 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146073518594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073518602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073518626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073518722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073520642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073526786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073551362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a457458680450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r90 : RobS (insert first (PHP 5 4)) 1 (↑a146073518594 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a146073518594 a146610389506 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610389506) ((3,3),true) ((4,1),false) (good_php_transport p5_23401 p4_2130 RUPResearch.KernelBase.u551911850602 a146610389506 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a148221002242 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148221002242) ((3,2),true) ((4,1),false) (good_php_transport p5_24301 p4_2310 RUPResearch.KernelBase.u551912243818 a148221002242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a457458680450 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457458680450) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_1203 RUPResearch.KernelBase.u689889647210 a457458680450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146073518594 a146073518594 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146073518594 a713143421450 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a713099446280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099446282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099446312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099446408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099446792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099454472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099479048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a715251157128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,3),true),((3,1),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r91 : RobS (insert first (PHP 5 4)) 1 (↑a713099446280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a713099446280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a713099446280 a713099446282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099446282) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0231 RUPResearch.KernelBase.u551911850602 a713099446282 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a713099446280 a713099446282 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099446282) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0231 RUPResearch.KernelBase.u551911850602 a713099446282 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713099446280 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099446280 a713099446312 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099446312) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0231 RUPResearch.KernelBase.u551912243818 a713099446312 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713099446408 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099446408) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0321 RUPResearch.KernelBase.u551912243818 a713099446408 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713099446792 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099446792) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_0231 RUPResearch.KernelBase.u551911850602 a713099446792 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713099446280 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099446280 a713099454472 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099454472) ((2,3),true) ((3,2),true) (good_php_transport p5_42103 p4_0231 RUPResearch.KernelBase.u551912243818 a713099454472 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713099479048 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099479048) ((2,3),true) ((3,2),true) (good_php_transport p5_42103 p4_0321 RUPResearch.KernelBase.u551912243818 a713099479048 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713099446280 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099446280 a713099446280 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099446280 a715253254280 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715253254280) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u689889647210 a715253254280 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a713099446280 a715251157128 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715251157128) ((2,3),true) ((2,3),true) (good_php_transport p5_40123 p4_3201 u561055433322 a715251157128 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713133000712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133000712) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_0231 RUPResearch.KernelBase.u551911850602 a713133000712 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713099446280 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099446280 a713636317192 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713636317192) ((2,3),true) ((3,3),true) (good_php_transport p5_42301 p4_0231 RUPResearch.KernelBase.u551912243818 a713636317192 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a715246929928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715246929928) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_0321 RUPResearch.KernelBase.u551912243818 a715246929928 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099446280 a713099446280 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a713099446280 a713099446280 ((4,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099446280 a713099446280 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099446280 a713099446280 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

def a693679325802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),true),((4,2),false),((4,3),false)}

def a728039064170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r92 : RobS (insert first (PHP 5 4)) 1 (↑a689350672490 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a689350672490 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a689350672490 a689350673002 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350673002) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u551912243818 a689350673002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a689350672490 a689350672490 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350673002 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350673002) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u551912243818 a689350673002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350674538 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350674538) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u551912243818 a689350674538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350680682 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350680682) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_2013 RUPResearch.KernelBase.u551911850602 a689350680682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350803562 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350803562) ((3,2),true) ((4,1),false) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u551912243818 a689350803562 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689351196778 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689351196778) ((3,2),true) ((4,1),false) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u551912243818 a689351196778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689352769642 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689352769642) ((3,2),true) ((4,1),false) (good_php_transport p5_02413 p4_2013 RUPResearch.KernelBase.u551911850602 a689352769642 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689384226922 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689384226922) ((3,2),true) ((4,1),false) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u551912243818 a689384226922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689484890218 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689484890218) ((3,2),true) ((4,1),false) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u551912243818 a689484890218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a689350672490 a689621213290 ((3,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689621213290) ((3,2),true) ((3,2),true) (good_php_transport p5_01243 p4_0123 u621170172010 a689621213290 (by decide +kernel) good621170172010) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a689350672490 a693679325802 ((4,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a693679325802) ((3,2),true) ((4,1),false) (good_php_transport p5_01243 p4_0123 u561055433322 a693679325802 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a728039064170 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728039064170) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_1203 RUPResearch.KernelBase.u689889647210 a728039064170 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689350672490 a689350672490 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a560501653610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501654122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501655658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501661802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501784682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560502177898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560503750762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560535208042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560635871338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a664119844970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r93 : RobS (insert first (PHP 5 4)) 1 (↑a560501653610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a560501653610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560501653610 a560501654122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a560501653610 a560501653610 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501654122 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501655658 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501655658) ((3,2),true) ((4,1),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501661802 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501661802) ((3,2),true) ((4,1),false) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u551912243818 a560501661802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501784682 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501784682) ((3,2),true) ((4,1),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u551911850602 a560501784682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560502177898 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560502177898) ((3,2),true) ((4,1),false) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u551912243818 a560502177898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560503750762 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560503750762) ((3,2),true) ((4,1),false) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u551912243818 a560503750762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560535208042 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535208042) ((3,2),true) ((4,1),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551911850602 a560535208042 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560635871338 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560635871338) ((3,2),true) ((4,1),false) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u551912243818 a560635871338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a664119844970 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a664119844970 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a560501653610 a664119844970 ((4,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a552045936746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045937258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045938794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045944938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046067818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046461034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552048033898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a586405675114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689755431018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r94 : RobS (insert first (PHP 5 4)) 1 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552045936746 a552045937258 (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552045936746 a552045936746 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045937258 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045938794 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045938794) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u551911850602 a552045938794 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045944938 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045944938) ((3,2),true) ((4,1),false) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u551912243818 a552045944938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552046067818 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046067818) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551912243818 a552046067818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552046461034 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046461034) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u551911850602 a552046461034 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552048033898 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552048033898) ((3,2),true) ((4,1),false) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u551912243818 a552048033898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a689788985450 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552045936746 a689755431018 ((3,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689755431018) ((3,2),true) ((3,2),true) (good_php_transport p5_01234 p4_2013 u561055433322 a689755431018 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a560635871338 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560635871338) ((3,2),true) ((4,1),false) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u551912243818 a560635871338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a586405675114 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586405675114) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u551911850602 a586405675114 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a689484890218 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689484890218) ((3,2),true) ((4,1),false) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u551912243818 a689484890218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551945273450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945273962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945275498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945281642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945404522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945797738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551947370602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a586305011818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r95 : RobS (insert first (PHP 5 4)) 1 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551945273450 a551945273962 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551945273450 a551945273450 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273962 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945275498 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((3,2),true) ((4,1),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945281642 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945281642) ((3,2),true) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u551912243818 a551945281642 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945404522 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945404522) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551911850602 a551945404522 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945797738 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945797738) ((3,2),true) ((4,1),false) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u551912243818 a551945797738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551947370602 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551947370602) ((3,2),true) ((4,1),false) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u551912243818 a551947370602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a689788985450 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586909517930 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586909517930) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u689889647210 a586909517930 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a560535208042 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535208042) ((3,2),true) ((4,1),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551911850602 a560535208042 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586305011818 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586305011818) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551912243818 a586305011818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a689384226922 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689384226922) ((3,2),true) ((4,1),false) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u551912243818 a689384226922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r95

end RUPResearch.KernelDominance7
