import KernelDominance4Node0

namespace RUPResearch.KernelDominance4

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137977930394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978061466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978454682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137986319002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a138112148122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a140125414042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a172337668762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r16 : RobS (insert first (PHP 5 4)) 1 (↑a137977930394 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137977930394 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977930394 a689889634970 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((3,3),false) ((3,3),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977930394 a137977930394 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a689889634970 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((3,3),false) ((3,3),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a172472444570 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137978061466 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978061466) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551911850602 a137978061466 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137978454682 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978454682) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551912243818 a137978454682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137986319002 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986319002) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u551912243818 a137986319002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a138011484826 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011484826) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551911850602 a138011484826 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a138112148122 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112148122) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551912243818 a138112148122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a140125414042 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125414042) ((3,3),false) ((3,3),false) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u551912243818 a140125414042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a146567864986 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((3,3),false) ((4,1),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a172337668762 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337668762) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551912243818 a172337668762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a687733744282 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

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

theorem r17 : RobS (insert first (PHP 5 4)) 1 (↑a545261570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a545261570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545261570 a545261578 (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261578) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u2149581322 a545261578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545261570 a545261570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a545261578 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261578) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u2149581322 a545261578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261602 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261602) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_2013 RUPResearch.KernelBase.u2149581322 a545261602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261698 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261698) ((3,3),false) ((4,0),true) (good_php_transport p5_02134 p4_3012 RUPResearch.KernelBase.u2149581322 a545261698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545262082 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545262082) ((3,3),false) ((4,0),true) (good_php_transport p5_10324 p4_0123 RUPResearch.KernelBase.u2149581322 a545262082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a545269762 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545269762) ((3,3),false) ((4,0),true) (good_php_transport p5_13024 p4_2103 RUPResearch.KernelBase.u2149581322 a545269762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545294338 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545294338) ((3,3),false) ((4,0),true) (good_php_transport p5_12034 p4_3102 RUPResearch.KernelBase.u2149581322 a545294338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545392642 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545392642) ((3,3),false) ((4,0),true) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u2149581322 a545392642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545785858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545785858) ((3,3),false) ((4,0),true) (good_php_transport p5_21034 p4_1302 RUPResearch.KernelBase.u2149581322 a545785858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a547358722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a547358722) ((3,3),false) ((4,0),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u2149581322 a547358722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a578816002 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578816002) ((3,3),false) ((4,0),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u2149581322 a578816002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a679479298 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a679479298) ((3,3),false) ((4,0),true) (good_php_transport p5_31024 p4_1203 RUPResearch.KernelBase.u2149581322 a679479298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a2692745218 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2692745218) ((3,3),false) ((3,3),false) (good_php_transport p5_32014 p4_3201 RUPResearch.KernelBase.u2149581322 a2692745218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a9135196162 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135196162) ((3,3),false) ((4,1),true) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u550293209602 a9135196162 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a34904999938 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904999938) ((3,3),false) ((4,0),true) (good_php_transport p5_14032 p4_1023 RUPResearch.KernelBase.u550293209602 a34904999938 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a137984215042 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137984215042) ((3,3),false) ((4,0),true) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u550293209602 a137984215042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a550301075458 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301075458) ((3,3),false) ((4,0),true) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u550293209602 a550301075458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a551911719530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a558379302912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,3),false)}

def a558379302914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379302920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379302944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379303040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379303424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379304960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379311104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379335680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379433984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379434665 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379477250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379827200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558381400064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558387691520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390379010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558513520640 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558916173824 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a560526786560 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a661997494304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713132869640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r18 : RobS (insert first (PHP 5 4)) 2 (↑a558379302912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558379302912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558379302912 a558379302914 (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558379302912 a558379302914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379302920 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302920 a558379434665 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a687733743770 a558379434665 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379302944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302944 a558379434665 (by decide +kernel) (learned_transport p5_01234 p4_2103 first a687733743770 a558379434665 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379303040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303040 a558379434665 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a687733743770 a558379434665 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379303424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303424 a558379434665 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a687733743770 a558379434665 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379304960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379304960 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379311104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379311104 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379335680 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379335680 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379433984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379433984 a558379434665 (by decide +kernel) (learned_transport p5_02134 p4_1203 first a687733743770 a558379434665 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379827200 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379827200 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a687733743770 a558390379010 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558381400064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558381400064 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_2103 first a687733743770 a558390379010 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558387691520 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558387691520 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a687733743770 a558390379010 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379302912 a558513520640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a558379302912 a558916173824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558916173824 a560132554880 (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a558379302912 a560526786560 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560526786560) (by decide +kernel) (transport p5_34012 p4_0312 a2570 a560526786560 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379302912 a661997494304 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661997494304) (by decide +kernel) (transport p5_43012 p4_0132 a551911719530 a661997494304 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558379302912 a713132869640 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713132869640) (by decide +kernel) (transport p5_43012 p4_0231 a551911719530 a713132869640 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false)}

def a42983227392 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,1),false)}

def a42983227394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983227400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983227424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983227520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983227904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983229440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983235584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983260160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983358464 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983359145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983401730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983751680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a42985324544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false),((4,1),false)}

def a42991616000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42994303490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a43520098304 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a45130711040 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735217160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a457455992960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r19 : RobS (insert first (PHP 5 4)) 2 (↑a42983227392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42983227392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42983227392 a42983227394 (by decide +kernel) (cube_mono a42983227394 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42983227392 a42983227394 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227394 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983227400 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227400 a42983359145 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983227424 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227424 a42983359145 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983227520 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227520 a42983359145 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983227904 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227904 a42983359145 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983229440 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983229440 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983235584 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983235584 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983260160 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983260160 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983358464 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983358464 a42983359145 (by decide +kernel) (learned_transport p5_02134 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983751680 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983751680 a42994303490 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a146567864474 a42994303490 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42985324544 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42985324544 a42994303490 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a146567864474 a42994303490 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42991616000 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42991616000 a42994303490 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a146567864474 a42994303490 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42983227392 a42983227392 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983227392 a43117445120 ((3,1),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a42983227392 a43520098304 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43520098304 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42983227392 a45130711040 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a45130711040) (by decide +kernel) (transport p5_43012 p4_0132 a8714 a45130711040 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a42983227392 a42983227392 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983227392 a42983227392 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983227392 a457455992960 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a457455992960) (by decide +kernel) (transport p5_43012 p4_0123 a551911719530 a457455992960 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42983227392 a661997494304 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661997494304) (by decide +kernel) (transport p5_43012 p4_0132 a551911719530 a661997494304 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a8757706752 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false)}

def a8757706754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757707264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757708800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757714944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757739520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757837824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757838505 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757881090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8758231040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8759803904 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8766095360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768782850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a146196660224 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148614684704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

theorem r20 : RobS (insert first (PHP 5 4)) 2 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8757706752 a8757706754 (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8757706752 a8757706754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757706760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a138011484314 a8757838505 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757706784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706784 a8757838505 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a138011484314 a8757838505 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757706880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706880 a8757838505 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a138011484314 a8757838505 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757707264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757707264 a8757838505 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a138011484314 a8757838505 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757708800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757708800 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757714944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757714944 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757739520 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757739520 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757837824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757837824 a8757838505 (by decide +kernel) (learned_transport p5_02134 p4_1203 first a138011484314 a8757838505 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8758231040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8758231040 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a138011484314 a8768782850 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8759803904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8759803904 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a138011484314 a8768782850 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8766095360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8766095360 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a138011484314 a8768782850 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a560132554880 ((3,2),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a8757706752 a148614684704 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a43117445120 ((4,1),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a8757706752 a146196660224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146196660224 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8757706752 a558513520640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) r10))

def a131594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false)}

def a558345748608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,3),false)}

def a558345748616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345748640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345749120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,0),false),((4,3),false)}

def a558345879680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false),((4,3),false)}

def a558346272896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false),((4,3),false)}

def a558354137216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558479966336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false),((4,3),false)}

def a560493232256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560500211840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,0),false),((4,3),false)}

def a560501648000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a661963940000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713099315336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r21 : RobS (insert first (PHP 5 4)) 2 (↑a558345748608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345748608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748608 a558345748610 (by decide +kernel) r1)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748608 a558345748610 ((0,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a558345748608 a558345748616 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748616 a558379434665 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a687733743770 a558379434665 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748608 a558345748640 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748640 a558379434665 (by decide +kernel) (learned_transport p5_01234 p4_2103 first a687733743770 a558379434665 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748608 a558345749120 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345749120 a560501648000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501648000) (by decide +kernel) (transport p5_14023 p4_0123 a551911719530 a560501648000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558345750656 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750656 a560501648000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501648000) (by decide +kernel) (transport p5_14023 p4_0123 a551911719530 a560501648000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558345756800 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756800 a560501648000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501648000) (by decide +kernel) (transport p5_14023 p4_0213 a551911719530 a560501648000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558345781376 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781376 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558345879680 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879680 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558346272896 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272896 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558347845760 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845760 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558354137216 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137216 a560501648000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501648000) (by decide +kernel) (transport p5_14023 p4_0123 a551911719530 a560501648000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558379303040 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303040 a558379434665 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a687733743770 a558379434665 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748608 a558479966336 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966336 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558882619520 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619520 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a560493232256 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560493232256) (by decide +kernel) (transport p5_40312 p4_3012 a131594 a560493232256 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748608 a661963940000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748608 a713099315336 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a524810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,1),false)}

def a558345748482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,3),false)}

def a558345748490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,3),false)}

def a558345748514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,3),false)}

def a558345748994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false),((4,3),false)}

def a558345879554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false),((4,3),false)}

def a558346272770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false),((4,3),false)}

def a558354137090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558479966210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a560493232130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501653610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a661963939874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713099315210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r22 : RobS (insert first (PHP 5 4)) 2 (↑a558345748482 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345748482 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748482 a558345748490 (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748482 a558345748490 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558345748514 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748514 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0213 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558345748610 ((0,3),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a558345748482 a558345748994 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748994 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a687733743770 a558390379010 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748482 a558345750530 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748482 a558345756674 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756674 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748482 a558345781250 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781250 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558345879554 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879554 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748482 a558346272770 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272770 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a687733743770 a558390379010 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748482 a558347845634 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845634 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_2103 first a687733743770 a558390379010 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748482 a558354137090 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137090 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04213 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558379302914 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a558345748482 a558479966210 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966210 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558882619394 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619394 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a560493232130 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560493232130) (by decide +kernel) (transport p5_40312 p4_0312 a524810 a560493232130 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748482 a661963939874 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748482 a713099315210 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2097674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,2),false)}

def a42949672962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,1),false)}

def a42949672994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,1),false)}

def a42949673090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,1),false)}

def a42949673474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false),((4,1),false)}

def a42949675010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,1),false)}

def a42949681154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false),((4,1),false)}

def a42949705730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false),((4,1),false)}

def a42949804034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false),((4,1),false)}

def a42950197250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42951770114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false),((4,1),false)}

def a42958061570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false),((4,1),false)}

def a43083890690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084417190 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43486543874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a45097156610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a457422438530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r23 : RobS (insert first (PHP 5 4)) 2 (↑a42949672962 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42949672962 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42949672962 a42949672970 (by decide +kernel) r2)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42949672962 a42949672962 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672962 a42949672970 ((0,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a42949672962 a42949672994 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949672994 a43084417190 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a146567864474 a43084417190 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42949673090 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673090 a43084417190 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a146567864474 a43084417190 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42949673474 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673474 a42994303490 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a146567864474 a42994303490 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42949675010 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949675010 a43084417190 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a146567864474 a43084417190 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42949681154 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949681154 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42949705730 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705730 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42949804034 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804034 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42950197250 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197250 a43084417190 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a146567864474 a43084417190 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42951770114 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770114 a42994303490 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a146567864474 a42994303490 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42958061570 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061570 a42994303490 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a146567864474 a42994303490 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a42983227394 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227394 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a43083890690 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890690 a43084417190 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a146567864474 a43084417190 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a42949672962 a43486543874 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543874 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949672962 a45097156610 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a45097156610) (by decide +kernel) (transport p5_40312 p4_0132 a2097674 a45097156610 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a42949672962 a42949672962 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672962 a42949672962 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672962 a457422438530 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42949672962 a661963939874 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a549755814018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,3),false)}

def a549755814530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,3),false)}

def a549755816066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,3),false)}

def a549755822210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,3),false)}

def a549755846786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,3),false)}

def a549755945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,3),false)}

def a549756338306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,3),false)}

def a549757911170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,3),false)}

def a549764202626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,3),false)}

def a549789368450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,3),false)}

def a549890031746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,3),false)}

def a550292684930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,3),false)}

def a551903297666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,3),false)}

def a551910277250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911713410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

def a584115552386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false),((4,3),false)}

def a584250296486 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a687194767490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,2),false),((4,3),false)}

theorem r24 : RobS (insert first (PHP 5 4)) 2 (↑a549755814018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814018 a687733743770 (by decide +kernel) r11)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814018 a687733743770 ((0,1),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a549755814018 a584250296486 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814018 a549755814530 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549755816066 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549755822210 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822210 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0213 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549755846786 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549755945090 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549756338306 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338306 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549757911170 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911170 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0213 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549764202626 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202626 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549789368450 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368450 a551542620290 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a549755814018 a549890031746 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031746 a584250296486 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549755814018 a550292684930 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684930 a687733743770 (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a549755814018 a551903297666 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551903297666) (by decide +kernel) (transport p5_03412 p4_3012 a131594 a551903297666 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a549755814018 a558345748610 ((4,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a549755814018 a584115552386 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552386 a584250296486 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549755814018 a687194767490 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767490 a687733743770 (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8589934722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false)}

def a8589935234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,0),false)}

def a8589936770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,0),false)}

def a8589942914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,0),false)}

def a8589967490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,0),false)}

def a8590065794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,0),false)}

def a8590459010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,0),false)}

def a8592031874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,0),false)}

def a8598323330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,0),false)}

def a8623489154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,0),false)}

def a8623663490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8634565250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8724152450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,0),false)}

def a9126805634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,0),false)}

def a10737418370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,0),false)}

def a146028888194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,2),false)}

theorem r25 : RobS (insert first (PHP 5 4)) 2 (↑a8589934722 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934722 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934722 a146567864474 (by decide +kernel) r12)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a146567864474 ((0,1),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a8589934722 a43084417190 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a146567864474 a43084417190 (by decide +kernel) (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a8589935234 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8589936770 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936770 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8589942914 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942914 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8589967490 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8590065794 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065794 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8590459010 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459010 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8592031874 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031874 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_2103 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8598323330 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323330 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8623489154 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489154 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8589934722 a8724152450 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a146567864474 a43084417190 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8589934722 a9126805634 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805634 a146567864474 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8589934722 a10737418370 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a10737418370) (by decide +kernel) (transport p5_04312 p4_0312 a524810 a10737418370 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a42949673090 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673090 a43084417190 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a146567864474 a43084417190 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8589934722 a146028888194 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888194 a146567864474 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8589934722 a558345748610 ((4,3),false) (by decide +kernel) (by decide +kernel) r1)

def a8589934602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false)}

def a8589935114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,0),false)}

def a8589936650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,0),false)}

def a8589942794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,0),false)}

def a8589967370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,0),false)}

def a8590065674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,0),false)}

def a8590458890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,0),false)}

def a8592031754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,0),false)}

def a8598323210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,0),false)}

def a8623489034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,0),false)}

def a8623663370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8634565130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8724152330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,0),false)}

def a9126805514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,0),false)}

def a10737418250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,0),false)}

def a11425415690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a146028888074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,2),false)}

theorem r26 : RobS (insert first (PHP 5 4)) 2 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934602 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a560501653610 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8589934602 a146567864474 ((0,3),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a8589934602 a8589935114 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977930394 a8634565130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8589936650 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977930394 a8623663370 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8589942794 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977930394 a8623663370 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8589967370 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8590065674 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977930394 a8623663370 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8590458890 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977930394 a8634565130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8592031754 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977930394 a8634565130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8598323210 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04213 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8623489034 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977930394 a8623663370 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8724152330 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a9126805514 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8589934602 a10737418250 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a10737418250) (by decide +kernel) (transport p5_04312 p4_0132 a2097674 a10737418250 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a42949672970 ((4,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a8589934602 a146028888074 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888074 a146567864474 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8589934602 a558345748490 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34393292928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false)}

def a34393292930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,1),false)}

def a34393292936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((4,1),false)}

def a34393292960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((4,1),false)}

def a34393293440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false),((4,1),false)}

def a34393294976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false),((4,1),false)}

def a34393301120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false),((4,1),false)}

def a34393325696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393424000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((4,1),false)}

def a34393817216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,1),false)}

def a34395390080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34401681536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false),((4,1),false)}

def a34527510656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528037030 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34930163840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false),((4,1),false)}

def a36540776576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a37145282696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a171832246400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a584149106816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false),((4,3),false)}

def a585902358656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

def a725883159170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r27 : RobS (insert first (PHP 5 4)) 2 (↑a34393292928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34393292928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34393292928 a34393292930 (by decide +kernel) (cube_mono a34393292930 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34393292928 a34393292930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292930 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a34393292928 a34393292936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292936 a42983359145 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a34393292928 a34393292960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292960 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a34393292928 a34393292928 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292928 a34393293440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393293440 a42983359145 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a34393292928 a34393294976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393294976 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a34393292928 a34393301120 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a137573203970 a34393301120 (by decide +kernel) (by decide +kernel) r6))
  · exact Or.inl (branch_weaken a34393292928 a34393325696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393325696 a585902358656 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a560132554880 a585902358656 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a34393292928 a34393424000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393424000 a42983359145 (by decide +kernel) (learned_transport p5_02134 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a34393292928 a34393817216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817216 a34528037030 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a34393292928 a34395390080 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a137573203970 a34395390080 (by decide +kernel) (by decide +kernel) r6))
  · exact Or.inl (branch_weaken a34393292928 a34401681536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401681536 a585902358656 (by decide +kernel) (learned_transport p5_02134 p4_1023 first a560132554880 a585902358656 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a34393292928 a34393292928 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292928 a34527510656 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510656 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a34393292928 a34930163840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163840 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34393292928 a36540776576 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a36540776576) (by decide +kernel) (transport p5_30412 p4_3012 a2097674 a36540776576 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a34393292928 a42983227520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227520 a42983359145 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a146567864474 a42983359145 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a34393292928 a34393292928 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292928 a171832246400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246400 a725883159170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 1 (↑a725883159170) (by decide +kernel) (transport p5_40123 p4_3120 a551911719530 a725883159170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34393292928 a584149106816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106816 a725883159170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 1 (↑a725883159170) (by decide +kernel) (transport p5_40123 p4_3120 a551911719530 a725883159170 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a167772162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false)}

def a167772194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,1),false)}

def a167772290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,1),false)}

def a167772674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,1),false)}

def a167903234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false),((3,1),false)}

def a168296450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a169869314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,1),false)}

def a34527510530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606725634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a140024750114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a549923586050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r28 : RobS (insert first (PHP 5 4)) 2 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772162 a167772170 (by decide +kernel) r3)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772162 a167772162 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772170 ((0,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a167772162 a167772194 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772194 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a167772290 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a167772674 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772674 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a138011484314 a8768782850 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a167774210 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774210 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a167780354 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780354 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a167804930 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a167903234 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a168296450 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a169869314 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869314 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a138011484314 a8768782850 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a176160770 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160770 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a138011484314 a8768782850 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a551542620290 ((3,2),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a167772162 a140024750114 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772162 a8757706754 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a34527510530 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510530 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a167772162 a137606725634 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725634 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a549923586050 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) r13))

def a8396810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false)}

def a137573171202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false)}

def a137573171210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,2),false)}

def a137573171234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,2),false)}

def a137573171330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,2),false)}

def a137573171714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false),((4,2),false)}

def a137573173250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,2),false)}

def a137573179394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,2),false)}

def a137573302274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573695490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575268354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a137581559810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a138110042114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112147610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720654850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a146163105794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148864369154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a171932909570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933436070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a687328985090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r29 : RobS (insert first (PHP 5 4)) 2 (↑a137573171202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573171202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171202 a137573171210 (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a138011484314 a138112147610 (by decide +kernel) (by decide +kernel) r14)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a137573171210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a138011484314 a138112147610 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a137573171202 a137573171234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171234 a171933436070 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a146567864474 a171933436070 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137573171202 a137573171330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a138011484314 a138112147610 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a137573171202 a137573171714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171714 a148864369154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a148864369154) (by decide +kernel) (transport p5_34012 p4_2130 a551911719530 a148864369154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137573173250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173250 a171933436070 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a146567864474 a171933436070 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137573171202 a137573179394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179394 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a138011484314 a138112147610 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a137573171202 a137573203970 ((1,3),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a137573171202 a137573302274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a148864369154) (by decide +kernel) (transport p5_34021 p4_2130 a551911719530 a148864369154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137573695490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695490 a171933436070 (by decide +kernel) (learned_transport p5_02134 p4_2013 first a146567864474 a171933436070 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137573171202 a137575268354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268354 a138112147610 (by decide +kernel) (learned_transport p5_02134 p4_1023 first a138011484314 a138112147610 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a137573171202 a137581559810 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a137573203970 a137581559810 (by decide +kernel) (by decide +kernel) r6))
  · exact Or.inl (branch_weaken a137573171202 a137606725634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725634 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a138110042114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042114 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a138011484314 a138112147610 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a137573171202 a139720654850 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a139720654850) (by decide +kernel) (transport p5_30412 p4_1302 a8396810 a139720654850 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137573171202 a146163105794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105794 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a171932909570 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909570 a171933436070 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a146567864474 a171933436070 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a687328985090 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985090 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549890031618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,3),false)}

def a549890031626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,3),false)}

def a549890031650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,3),false)}

def a549890032130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false),((4,3),false)}

def a549890033666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,3),false)}

def a549890039810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890064386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,3),false)}

def a549890162690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890555906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a549892128770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549898420226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a550426902530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a552037515266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045936746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a561181229570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a584249769986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false),((4,3),false)}

theorem r30 : RobS (insert first (PHP 5 4)) 2 (↑a549890031618 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890031618 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890031618 a549890031626 (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031618 a549890031626 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890031650 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031650 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890031746 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031746 a584250296486 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549890031618 a549890032130 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890032130 a561181229570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a561181229570) (by decide +kernel) (transport p5_34012 p4_3120 a551911719530 a561181229570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890033666 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549890031618 a549890039810 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a550292686850 a549890039810 (by decide +kernel) (by decide +kernel) r7))
  · exact Or.inl (branch_weaken a549890031618 a549890064386 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064386 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890162690 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a561181229570) (by decide +kernel) (transport p5_34021 p4_3120 a551911719530 a561181229570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890555906 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555906 a584250296486 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549890031618 a549892128770 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a550292686850 a549892128770 (by decide +kernel) (by decide +kernel) r7))
  · exact Or.inl (branch_weaken a549890031618 a549898420226 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420226 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03214 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549923586050 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031618 a550426902530 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902530 a551542620290 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a549890031618 a552037515266 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552037515266) (by decide +kernel) (transport p5_34012 p4_3102 a2097674 a552037515266 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890031618 a558479966210 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966210 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a584249769986 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249769986 a584250296486 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549890031618 a687328985090 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985090 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a33554562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false)}

def a33555074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,0),false)}

def a33556610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,0),false)}

def a33562754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,0),false)}

def a33587330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,0),false)}

def a33685634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,0),false)}

def a34078850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false)}

def a35651714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,0),false)}

def a41943170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,0),false)}

def a570425474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,2),false)}

def a2181038210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false)}

def a137472508034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,2),false)}

theorem r31 : RobS (insert first (PHP 5 4)) 2 (↑a33554562 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554562 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554562 a138011484314 (by decide +kernel) r14)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554562 a33554562 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a138011484314 ((0,1),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a33554562 a34528037030 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a33554562 a33554562 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a33555074 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a33556610 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556610 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a33562754 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562754 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a33587330 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a33685634 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685634 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a34078850 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078850 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a35651714 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651714 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_2103 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a41943170 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943170 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a33554562 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a167772290 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a33554562 a570425474 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425474 a138011484314 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a33554562 a2181038210 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2181038210) (by decide +kernel) (transport p5_03124 p4_0312 a2570 a2181038210 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a33554562 a8623489154 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489154 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a33554562 a34393292930 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292930 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a138011484314 a34528037030 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a33554562 a137472508034 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a33554562 a549789368450 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368450 a551542620290 (by decide +kernel) r13))

#print axioms r31

end RUPResearch.KernelDominance4
