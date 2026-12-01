import KernelDominance2Node0

namespace RUPResearch.KernelDominance2

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a561181229570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181229578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181229602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181229698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181231618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181237762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181262338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181753858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561183326722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561189618178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a664262550050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a715800578570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r16 : RobS (insert first (PHP 5 4)) 1 (↑a561181229570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a561181229570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a561181229570 a561181229578 (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229578) ((4,1),false) ((4,2),false) (good_php_transport p5_30412 p4_1320 RUPResearch.KernelBase.u551912243818 a561181229578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229578 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229578) ((4,1),false) ((4,2),false) (good_php_transport p5_30412 p4_1320 RUPResearch.KernelBase.u551912243818 a561181229578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229602 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229602) ((4,1),false) ((4,2),false) (good_php_transport p5_30412 p4_2310 RUPResearch.KernelBase.u551912243818 a561181229602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229698 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229698) ((4,1),false) ((4,2),false) (good_php_transport p5_30412 p4_3120 RUPResearch.KernelBase.u551911850602 a561181229698 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181231618 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181231618) ((4,1),false) ((4,2),false) (good_php_transport p5_31402 p4_1320 RUPResearch.KernelBase.u551912243818 a561181231618 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181237762 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181237762) ((4,1),false) ((4,2),false) (good_php_transport p5_31402 p4_2310 RUPResearch.KernelBase.u551912243818 a561181237762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181262338 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181262338) ((4,1),false) ((4,2),false) (good_php_transport p5_31402 p4_3120 RUPResearch.KernelBase.u551911850602 a561181262338 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181753858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181753858) ((4,1),false) ((4,2),false) (good_php_transport p5_32401 p4_1320 RUPResearch.KernelBase.u551912243818 a561181753858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561183326722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561183326722) ((4,1),false) ((4,2),false) (good_php_transport p5_32401 p4_2310 RUPResearch.KernelBase.u551912243818 a561183326722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561189618178 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189618178) ((4,1),false) ((4,2),false) (good_php_transport p5_32401 p4_3120 RUPResearch.KernelBase.u551911850602 a561189618178 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a561181229570 a561181229570 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a664262550050 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664262550050) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_1302 RUPResearch.KernelBase.u689889647210 a664262550050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a715800578570 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715800578570) ((4,2),false) ((4,2),false) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u689889647210 a715800578570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

def a664119844970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a715255220330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r17 : RobS (insert first (PHP 5 4)) 1 (↑a560501653610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a560501653610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560501653610 a560501654122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((4,1),false) ((4,2),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a560501653610 a560501653610 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501654122 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((4,1),false) ((4,2),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501655658 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501655658) ((4,1),false) ((4,2),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501661802 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501661802) ((4,1),false) ((4,2),false) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u551912243818 a560501661802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501784682 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501784682) ((4,1),false) ((4,2),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u551911850602 a560501784682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560502177898 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560502177898) ((4,1),false) ((4,2),false) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u551912243818 a560502177898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560503750762 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560503750762) ((4,1),false) ((4,2),false) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u551912243818 a560503750762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560535208042 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535208042) ((4,1),false) ((4,2),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551911850602 a560535208042 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560635871338 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560635871338) ((4,1),false) ((4,2),false) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u551912243818 a560635871338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a561038524522 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561038524522) ((4,1),false) ((4,2),false) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u551912243818 a561038524522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560501653610 a664119844970 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a715255220330 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715255220330) ((4,2),false) ((4,2),false) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u689889647210 a715255220330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560501653610 a560501653610 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558379434665 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379436713 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379442857 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379467433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379958953 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558381531817 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558387823273 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558513652393 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558916305577 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a560526918313 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a661997626025 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713133001385 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r18 : RobS (insert first (PHP 5 4)) 1 (↑a558379434665 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a558379434665 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558379434665 a558379436713 (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((3,3),true) ((4,1),false) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a558379434665 a558379434665 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379436713 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((3,3),true) ((4,1),false) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379442857 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379442857) ((3,3),true) ((4,1),false) (good_php_transport p5_01423 p4_2310 RUPResearch.KernelBase.u551912243818 a558379442857 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379467433 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379467433) ((3,3),true) ((4,1),false) (good_php_transport p5_01423 p4_3120 RUPResearch.KernelBase.u551911850602 a558379467433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379958953 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379958953) ((3,3),true) ((4,1),false) (good_php_transport p5_02413 p4_1320 RUPResearch.KernelBase.u551912243818 a558379958953 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558381531817 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558381531817) ((3,3),true) ((4,1),false) (good_php_transport p5_02413 p4_2310 RUPResearch.KernelBase.u551912243818 a558381531817 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558387823273 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558387823273) ((3,3),true) ((4,1),false) (good_php_transport p5_02413 p4_3120 RUPResearch.KernelBase.u551911850602 a558387823273 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558513652393 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558513652393) ((3,3),true) ((4,1),false) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u551912243818 a558513652393 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558916305577 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558916305577) ((3,3),true) ((4,1),false) (good_php_transport p5_03412 p4_2310 RUPResearch.KernelBase.u551912243818 a558916305577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a560526918313 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526918313) ((4,1),false) ((4,2),false) (good_php_transport p5_03412 p4_3120 RUPResearch.KernelBase.u551911850602 a560526918313 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a661997626025 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a661997626025) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_1302 RUPResearch.KernelBase.u689889647210 a661997626025 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a713133001385 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((4,2),false) ((4,2),false) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a11425415690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425423882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425939978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433804298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45785154058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148864369162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r19 : RobS (insert first (PHP 5 4)) 1 (↑a11425415690 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11425415690 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415690 a561189651050 (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),false) ((4,2),false) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a561189651050 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),false) ((4,2),false) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a148866474650 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((4,2),false) ((4,2),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425417738 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425417738) ((4,1),false) ((4,2),false) (good_php_transport p5_30124 p4_1230 RUPResearch.KernelBase.u551911850602 a11425417738 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425423882 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425423882) ((4,1),false) ((4,2),false) (good_php_transport p5_30124 p4_1230 RUPResearch.KernelBase.u551912243818 a11425423882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425448458 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425448458) ((4,1),false) ((4,2),false) (good_php_transport p5_30124 p4_1320 RUPResearch.KernelBase.u551912243818 a11425448458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425939978 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425939978) ((4,1),false) ((4,2),false) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551911850602 a11425939978 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11427512842 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512842) ((4,1),false) ((4,2),false) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551912243818 a11427512842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11433804298 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433804298) ((4,1),false) ((4,2),false) (good_php_transport p5_30214 p4_1320 RUPResearch.KernelBase.u551912243818 a11433804298 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11425415690 a11425415690 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a45785154058 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154058) ((4,1),false) ((4,1),false) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551911850602 a45785154058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a148864369162 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369162) ((4,2),false) ((4,2),false) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551912243818 a148864369162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a561181229578 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229578) ((4,1),false) ((4,2),false) (good_php_transport p5_30412 p4_1320 RUPResearch.KernelBase.u551912243818 a561181229578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a11425415810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425424002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425940098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433804418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45785154178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785680550 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148864369282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r20 : RobS (insert first (PHP 5 4)) 1 (↑a11425415810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11425415810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415810 a148866474650 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((4,2),false) ((4,2),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a148866474650 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((4,2),false) ((4,2),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a45785680550 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425417858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425417858) ((4,1),false) ((4,2),false) (good_php_transport p5_31024 p4_1320 RUPResearch.KernelBase.u551912243818 a11425417858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425424002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425424002) ((4,1),false) ((4,2),false) (good_php_transport p5_31024 p4_2310 RUPResearch.KernelBase.u551912243818 a11425424002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425448578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425448578) ((4,1),false) ((4,2),false) (good_php_transport p5_30124 p4_3120 RUPResearch.KernelBase.u551911850602 a11425448578 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425940098 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425940098) ((4,1),false) ((4,2),false) (good_php_transport p5_32014 p4_1320 RUPResearch.KernelBase.u551912243818 a11425940098 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11427512962 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512962) ((4,1),false) ((4,2),false) (good_php_transport p5_32014 p4_2310 RUPResearch.KernelBase.u551912243818 a11427512962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11433804418 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433804418) ((4,1),false) ((4,2),false) (good_php_transport p5_30214 p4_3120 RUPResearch.KernelBase.u551911850602 a11433804418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11425415810 a11425415810 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a45785154178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154178) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_1320 RUPResearch.KernelBase.u551912243818 a45785154178 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a148864369282 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369282) ((4,2),false) ((4,2),false) (good_php_transport p5_34012 p4_2310 RUPResearch.KernelBase.u551912243818 a148864369282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a561181229698 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229698) ((4,1),false) ((4,2),false) (good_php_transport p5_30412 p4_3120 RUPResearch.KernelBase.u551911850602 a561181229698 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a552045936746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045937258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045938794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045944938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046067818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046461034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552048033898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a586405675114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689484890218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r21 : RobS (insert first (PHP 5 4)) 1 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552045936746 a552045937258 (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552045936746 a552045936746 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045937258 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045938794 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045938794) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u551911850602 a552045938794 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045944938 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045944938) ((4,1),false) ((4,2),false) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u551912243818 a552045944938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552046067818 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046067818) ((4,1),false) ((4,2),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551912243818 a552046067818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552046461034 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046461034) ((4,1),false) ((4,2),false) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u551911850602 a552046461034 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552048033898 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552048033898) ((4,1),false) ((4,2),false) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u551912243818 a552048033898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a689788985450 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((4,2),false) ((4,2),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a561189651050 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),false) ((4,2),false) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a560635871338 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560635871338) ((4,1),false) ((4,2),false) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u551912243818 a560635871338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a586405675114 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586405675114) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u551911850602 a586405675114 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a689484890218 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689484890218) ((4,2),false) ((4,2),false) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u551912243818 a689484890218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551945273450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945273962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945275498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945281642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945404522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945797738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551947370602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a586305011818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586909517930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a689384226922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r22 : RobS (insert first (PHP 5 4)) 1 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551945273450 a551945273962 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551945273450 a551945273450 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273962 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945275498 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((4,1),false) ((4,2),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945281642 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945281642) ((4,1),false) ((4,2),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u551912243818 a551945281642 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945404522 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945404522) ((4,1),false) ((4,2),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551911850602 a551945404522 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945797738 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945797738) ((4,1),false) ((4,2),false) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u551912243818 a551945797738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551947370602 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551947370602) ((4,1),false) ((4,2),false) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u551912243818 a551947370602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a689788985450 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((4,2),false) ((4,2),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586909517930 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586909517930) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u689889647210 a586909517930 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a560535208042 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535208042) ((4,1),false) ((4,2),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551911850602 a560535208042 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586305011818 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586305011818) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551912243818 a586305011818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a689384226922 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689384226922) ((4,2),false) ((4,2),false) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u551912243818 a689384226922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a10771104425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771106473 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771112617 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771137193 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771628713 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10773201577 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10779493033 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a45130842793 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735348905 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148210057897 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r23 : RobS (insert first (PHP 5 4)) 1 (↑a10771104425 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10771104425 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10771104425 a10771106473 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a10771104425 a10771104425 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771106473 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771112617 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771112617) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_2310 RUPResearch.KernelBase.u551912243818 a10771112617 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771137193 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771137193) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_3120 RUPResearch.KernelBase.u551911850602 a10771137193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771628713 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771628713) ((4,1),false) ((4,2),false) (good_php_transport p5_02314 p4_1320 RUPResearch.KernelBase.u551912243818 a10771628713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10773201577 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10773201577) ((4,1),false) ((4,2),false) (good_php_transport p5_02314 p4_2310 RUPResearch.KernelBase.u551912243818 a10773201577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10779493033 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10779493033) ((4,1),false) ((4,2),false) (good_php_transport p5_02314 p4_3120 RUPResearch.KernelBase.u551911850602 a10779493033 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a148614816425 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((4,2),false) ((4,2),false) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a45735348905 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a45130842793 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45130842793) ((4,1),false) ((4,1),false) (good_php_transport p5_04312 p4_1320 RUPResearch.KernelBase.u551912243818 a45130842793 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a148210057897 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148210057897) ((4,2),false) ((4,2),false) (good_php_transport p5_04312 p4_2310 RUPResearch.KernelBase.u551912243818 a148210057897 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a560526918313 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526918313) ((4,1),false) ((4,2),false) (good_php_transport p5_03412 p4_3120 RUPResearch.KernelBase.u551911850602 a560526918313 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a8757838505 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757840553 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757846697 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757871273 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8758362793 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8759935657 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8766227113 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a43117576873 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a146196791977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

theorem r24 : RobS (insert first (PHP 5 4)) 1 (↑a8757838505 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8757838505 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8757838505 a8757840553 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((3,3),true) ((4,1),false) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8757838505 a8757838505 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757840553 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((3,3),true) ((4,1),false) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757846697 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757846697) ((3,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1230 RUPResearch.KernelBase.u551912243818 a8757846697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757871273 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757871273) ((3,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u551912243818 a8757871273 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8758362793 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362793) ((3,3),true) ((4,1),false) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u551911850602 a8758362793 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8759935657 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8759935657) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_1230 RUPResearch.KernelBase.u551912243818 a8759935657 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8766227113 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8766227113) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_1320 RUPResearch.KernelBase.u551912243818 a8766227113 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a560132686505 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a148614816425 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((4,2),false) ((4,2),false) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a43117576873 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117576873) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551911850602 a43117576873 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a146196791977 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146196791977) ((4,2),false) ((4,2),false) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551912243818 a146196791977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a558513652393 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558513652393) ((3,3),true) ((4,1),false) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u551912243818 a558513652393 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a551911721066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911852138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912245354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913818218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a552448591978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a586271459434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a689350674538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r25 : RobS (insert first (PHP 5 4)) 1 (↑a551911721066 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911721066 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911721066 a689889647210 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((4,2),false) ((4,2),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911721066 a551911721066 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a689889647210 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((4,2),false) ((4,2),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a560535349610 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((4,1),false) ((4,2),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911852138 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911852138) ((4,1),false) ((4,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u551912243818 a551911852138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551912245354 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912245354) ((4,1),false) ((4,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u551911850602 a551912245354 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551913818218 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913818218) ((4,1),false) ((4,2),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u551912243818 a551913818218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551945275498 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((4,1),false) ((4,2),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a552045938794 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045938794) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u551911850602 a552045938794 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a552448591978 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448591978) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u551912243818 a552448591978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a560501655658 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501655658) ((4,1),false) ((4,2),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a586271459434 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271459434) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u551911850602 a586271459434 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a689350674538 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350674538) ((4,2),false) ((4,2),false) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u551912243818 a689350674538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551911719530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911850602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912243818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913816682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a552448590442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a586271457898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586406209130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689350673002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r26 : RobS (insert first (PHP 5 4)) 1 (↑a551911719530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911719530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911719530 a689889647210 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((4,2),false) ((4,2),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719530 a551911719530 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a689889647210 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((4,2),false) ((4,2),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586406209130 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911850602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911850602) ((4,1),false) ((4,2),false) RUPResearch.KernelBase.good551911850602 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551912243818 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912243818) ((4,1),false) ((4,2),false) RUPResearch.KernelBase.good551912243818 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551913816682 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913816682) ((4,1),false) ((4,2),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u551912243818 a551913816682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551945273962 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a552045937258 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a552448590442 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448590442) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u551912243818 a552448590442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a560501654122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((4,1),false) ((4,2),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586271457898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271457898) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551912243818 a586271457898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a689350673002 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350673002) ((4,2),false) ((4,2),false) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u551912243818 a689350673002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8623653545 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8624177833 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8625750697 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8632042153 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a9160524457 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a42983391913 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a43118143145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a146062607017 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

theorem r27 : RobS (insert first (PHP 5 4)) 1 (↑a8623653545 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623653545 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623653545 a146601581225 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((4,2),false) ((4,2),false) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623653545 a8623653545 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a146601581225 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((4,2),false) ((4,2),false) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a43118143145 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8624177833 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624177833) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1320 RUPResearch.KernelBase.u551912243818 a8624177833 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8625750697 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625750697) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_2310 RUPResearch.KernelBase.u551912243818 a8625750697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8632042153 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632042153) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_3120 RUPResearch.KernelBase.u551911850602 a8632042153 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8757871273 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757871273) ((3,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u551912243818 a8757871273 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a9160524457 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160524457) ((3,3),true) ((4,1),false) (good_php_transport p5_03124 p4_2310 RUPResearch.KernelBase.u551912243818 a9160524457 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a10771137193 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771137193) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_3120 RUPResearch.KernelBase.u551911850602 a10771137193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a42983391913 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983391913) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_1320 RUPResearch.KernelBase.u551912243818 a42983391913 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a146062607017 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062607017) ((4,2),false) ((4,2),false) (good_php_transport p5_04123 p4_2310 RUPResearch.KernelBase.u551912243818 a146062607017 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a558379467433 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379467433) ((3,3),true) ((4,1),false) (good_php_transport p5_01423 p4_3120 RUPResearch.KernelBase.u551911850602 a558379467433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a8623622825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false)}

def a8624147113 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8625719977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8632011433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a9160493737 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a42983361193 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a146062576297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

theorem r28 : RobS (insert first (PHP 5 4)) 1 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623622825 a560535333545 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((4,1),false) ((4,2),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623622825 a8623622825 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a560535333545 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((4,1),false) ((4,2),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146601581225 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((4,2),false) ((4,2),false) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8624147113 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8625719977 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625719977) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551912243818 a8625719977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8632011433 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632011433) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u551912243818 a8632011433 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8757840553 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((3,3),true) ((4,1),false) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a9160493737 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160493737) ((3,3),true) ((4,1),false) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551912243818 a9160493737 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a10771106473 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((4,1),false) ((4,2),false) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a42983361193 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983361193) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551911850602 a42983361193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146062576297 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((4,2),false) ((4,2),false) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a558379436713 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((3,3),true) ((4,1),false) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a41951240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false)}

def a41951242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false),((3,0),false)}

def a41951272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,3),false),((3,0),false)}

def a41951368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false),((3,0),false)}

def a41951752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,3),false),((3,0),false)}

def a41953288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,3),false),((3,0),false)}

def a41984008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,3),false),((3,0),false)}

def a42082312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false),((3,0),false)}

def a42475528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,3),false),((3,0),false)}

def a44048392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false)}

def a176168968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((3,1),false)}

def a578822152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((3,2),false)}

def a2189434888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((3,3),false)}

def a34401689608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a137480904712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,2),false)}

theorem r29 : RobS (insert first (PHP 5 4)) 1 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41951240 a41951242 (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,3),true) ((4,1),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41951240 a41951242 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,3),true) ((4,1),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951272 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951272) ((3,3),true) ((4,1),false) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u2149581322 a41951272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951368 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951368) ((3,3),true) ((4,1),false) (good_php_transport p5_02314 p4_3102 RUPResearch.KernelBase.u2149581322 a41951368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951752 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951752) ((3,3),true) ((4,1),false) (good_php_transport p5_13024 p4_0213 RUPResearch.KernelBase.u2149581322 a41951752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41953288 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41953288) ((3,3),true) ((4,1),false) (good_php_transport p5_10324 p4_1203 RUPResearch.KernelBase.u2149581322 a41953288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41984008 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41984008) ((3,3),true) ((4,1),false) (good_php_transport p5_12304 p4_3201 RUPResearch.KernelBase.u2149581322 a41984008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42082312 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42082312) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u2149581322 a42082312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42475528 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42475528) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_1302 RUPResearch.KernelBase.u2149581322 a42475528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a44048392 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44048392) ((3,3),true) ((4,1),false) (good_php_transport p5_21304 p4_2301 RUPResearch.KernelBase.u2149581322 a44048392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951240 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a176168968 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176168968) ((3,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1023 RUPResearch.KernelBase.u2149581322 a176168968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a578822152 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578822152) ((3,3),true) ((4,1),false) (good_php_transport p5_31024 p4_2013 RUPResearch.KernelBase.u2149581322 a578822152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a2189434888 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189434888) ((4,1),false) ((4,2),false) (good_php_transport p5_32014 p4_3012 RUPResearch.KernelBase.u2149581322 a2189434888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a8631885832 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8631885832) ((3,3),true) ((4,1),false) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u550293209602 a8631885832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a34401689608 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401689608) ((4,1),false) ((4,1),false) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u550293209602 a34401689608 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a137480904712 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480904712) ((4,2),false) ((4,2),false) (good_php_transport p5_14302 p4_2013 RUPResearch.KernelBase.u550293209602 a137480904712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a549797765128 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,3),true) ((4,1),false) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a2149582850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149582858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149582882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149582978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149583362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149591042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false),((3,3),false)}

def a2149615618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false),((3,3),false)}

def a2149713922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false),((3,3),false)}

def a2150107138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false),((3,3),false)}

def a2157971458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((3,3),false)}

def a2183137282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false),((3,3),false)}

def a2283800578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a2686453762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a10739517442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a36509321218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a139588536322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,2),false)}

theorem r30 : RobS (insert first (PHP 5 4)) 1 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149582850 a2149582858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582858) ((4,1),false) ((4,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149582858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582858) ((4,1),false) ((4,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582882) ((4,1),false) ((4,2),false) (good_php_transport p5_02134 p4_2013 RUPResearch.KernelBase.u2149581322 a2149582882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582978) ((4,1),false) ((4,2),false) (good_php_transport p5_03124 p4_3012 RUPResearch.KernelBase.u2149581322 a2149582978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149583362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149583362) ((4,1),false) ((4,2),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u2149581322 a2149583362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149591042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149591042) ((4,1),false) ((4,2),false) (good_php_transport p5_12034 p4_2103 RUPResearch.KernelBase.u2149581322 a2149591042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149615618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149615618) ((4,1),false) ((4,2),false) (good_php_transport p5_13024 p4_3102 RUPResearch.KernelBase.u2149581322 a2149615618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149713922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149713922) ((4,1),false) ((4,2),false) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u2149581322 a2149713922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2150107138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2150107138) ((4,1),false) ((4,2),false) (good_php_transport p5_21034 p4_1203 RUPResearch.KernelBase.u2149581322 a2150107138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2157971458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2157971458) ((4,1),false) ((4,2),false) (good_php_transport p5_23014 p4_3201 RUPResearch.KernelBase.u2149581322 a2157971458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2183137282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183137282) ((4,1),false) ((4,2),false) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u2149581322 a2183137282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2283800578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2283800578) ((4,1),false) ((4,2),false) (good_php_transport p5_31024 p4_1302 RUPResearch.KernelBase.u2149581322 a2283800578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2686453762 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2686453762) ((4,1),false) ((4,2),false) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u2149581322 a2686453762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a10739517442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739517442) ((4,1),false) ((4,2),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u550293209602 a10739517442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a36509321218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509321218) ((4,1),false) ((4,1),false) (good_php_transport p5_14023 p4_1023 RUPResearch.KernelBase.u550293209602 a36509321218 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a139588536322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588536322) ((4,2),false) ((4,2),false) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u550293209602 a139588536322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a551905396738 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551905396738) ((4,1),false) ((4,2),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a545261570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false)}

def a545261578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false),((3,2),false)}

def a545261602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false),((3,2),false)}

def a545261698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false),((3,2),false)}

def a545262082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false),((3,2),false)}

def a545269762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false),((3,2),false)}

def a545294338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false),((3,2),false)}

def a545392642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false),((3,2),false)}

def a545785858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false),((3,2),false)}

def a547358722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((3,2),false)}

def a578816002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false),((3,2),false)}

def a679479298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a2692745218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((3,3),false)}

def a9135196162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a34904999938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a137984215042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,2),false)}

theorem r31 : RobS (insert first (PHP 5 4)) 1 (↑a545261570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a545261570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545261570 a545261578 (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261578) ((3,3),true) ((4,1),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u2149581322 a545261578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545261570 a545261570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a545261578 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261578) ((3,3),true) ((4,1),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u2149581322 a545261578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261602 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261602) ((3,3),true) ((4,1),false) (good_php_transport p5_03124 p4_2013 RUPResearch.KernelBase.u2149581322 a545261602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261698 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261698) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_3012 RUPResearch.KernelBase.u2149581322 a545261698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545262082 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545262082) ((3,3),true) ((4,1),false) (good_php_transport p5_10324 p4_0123 RUPResearch.KernelBase.u2149581322 a545262082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a545269762 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545269762) ((3,3),true) ((4,1),false) (good_php_transport p5_13024 p4_2103 RUPResearch.KernelBase.u2149581322 a545269762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545294338 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545294338) ((3,3),true) ((4,1),false) (good_php_transport p5_12034 p4_3102 RUPResearch.KernelBase.u2149581322 a545294338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545392642 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545392642) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u2149581322 a545392642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545785858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545785858) ((3,3),true) ((4,1),false) (good_php_transport p5_21034 p4_1302 RUPResearch.KernelBase.u2149581322 a545785858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a547358722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a547358722) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u2149581322 a547358722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a578816002 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578816002) ((3,3),true) ((4,1),false) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u2149581322 a578816002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a679479298 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a679479298) ((3,3),true) ((4,1),false) (good_php_transport p5_31024 p4_1203 RUPResearch.KernelBase.u2149581322 a679479298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a2692745218 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2692745218) ((4,1),false) ((4,2),false) (good_php_transport p5_32014 p4_3201 RUPResearch.KernelBase.u2149581322 a2692745218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a9135196162 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135196162) ((3,3),true) ((4,1),false) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u550293209602 a9135196162 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a34904999938 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904999938) ((4,1),false) ((4,1),false) (good_php_transport p5_14032 p4_1023 RUPResearch.KernelBase.u550293209602 a34904999938 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a137984215042 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137984215042) ((4,2),false) ((4,2),false) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u550293209602 a137984215042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a550301075458 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301075458) ((3,3),true) ((4,1),false) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u550293209602 a550301075458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

#print axioms r31

end RUPResearch.KernelDominance2
