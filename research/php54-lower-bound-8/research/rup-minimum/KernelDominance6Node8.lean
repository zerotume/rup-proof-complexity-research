import KernelDominance6Node7

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a549756346370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756346378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756346402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756346498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756346882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756348418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756379138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false),((4,3),false)}

def a549756477442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,1),false),((4,3),false)}

def a549758443522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,2),false),((4,3),false)}

def a549764734978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,3),false),((4,3),false)}

def a549789900802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a551903830018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,3),false),((4,3),false)}

def a558346280962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,0),false),((4,3),false)}

def a584116084738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,1),false),((4,3),false)}

def a687195299842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r128 : RobS (insert first (PHP 5 4)) 1 (↑a549756346370 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549756346370 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756346370 a549756346378 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346378) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_1023 RUPResearch.KernelBase.u2149581322 a549756346378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756346370 a549756346370 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756346370 a549756346378 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346378) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_1023 RUPResearch.KernelBase.u2149581322 a549756346378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346402 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346402) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_2013 RUPResearch.KernelBase.u2149581322 a549756346402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346498 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346498) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_3012 RUPResearch.KernelBase.u2149581322 a549756346498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346882 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346882) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_0213 RUPResearch.KernelBase.u2149581322 a549756346882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756348418 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756348418) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_1203 RUPResearch.KernelBase.u2149581322 a549756348418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346370 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756346370 a549756379138 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756379138) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_3201 RUPResearch.KernelBase.u2149581322 a549756379138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756477442 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756477442) ((2,3),true) ((3,2),true) (good_php_transport p5_20143 p4_0123 RUPResearch.KernelBase.u2149581322 a549756477442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346370 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756346370 a549758443522 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758443522) ((2,3),true) ((3,2),true) (good_php_transport p5_21043 p4_2103 RUPResearch.KernelBase.u2149581322 a549758443522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549764734978 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764734978) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_3102 RUPResearch.KernelBase.u2149581322 a549764734978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549789900802 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900802) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u550293209602 a549789900802 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549890564098 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890564098) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u550293209602 a549890564098 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a550293217282 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293217282) ((2,3),true) ((3,3),true) (good_php_transport p5_13024 p4_2013 RUPResearch.KernelBase.u550293209602 a550293217282 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a551903830018 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551903830018) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_3012 RUPResearch.KernelBase.u550293209602 a551903830018 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a558346280962 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558346280962) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0312 RUPResearch.KernelBase.u2149581322 a558346280962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a584116084738 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584116084738) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u2149581322 a584116084738 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a687195299842 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687195299842) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_2301 RUPResearch.KernelBase.u2149581322 a687195299842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346370 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a687733743770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733744282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733745818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733776538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733874842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687734268058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687742132378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687767298202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687867961498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a689881227418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r129 : RobS (insert first (PHP 5 4)) 1 (↑a687733743770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a687733743770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687733743770 a687733744282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a687733743770 a687733743770 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733744282 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733745818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733745818) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u551912243818 a687733745818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733776538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733776538) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u551911850602 a687733776538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733874842 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733874842) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u551912243818 a687733874842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687734268058 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687734268058) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u551912243818 a687734268058 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687742132378 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687742132378) ((3,3),true) ((4,1),true) (good_php_transport p5_02413 p4_3012 RUPResearch.KernelBase.u551911850602 a687742132378 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687767298202 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687767298202) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u551912243818 a687767298202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687867961498 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687867961498) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u551912243818 a687867961498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a689881227418 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689881227418) ((2,3),true) ((4,1),true) (good_php_transport p5_03412 p4_3012 RUPResearch.KernelBase.u551911850602 a689881227418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a713638291610 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a726422135450 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a172337668250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172337668762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172337670298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172337701018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172337799322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172338192538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172346056858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172371222682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

def a172471885978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a174485151898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r130 : RobS (insert first (PHP 5 4)) 1 (↑a172337668250 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a172337668250 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a172337668250 a172337668762 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337668762) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551912243818 a172337668762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a172337668250 a172337668250 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172337668250 a172337668250 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a172337668250 a172337668250 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172337668250 a172337668250 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172337668250 a172337668762 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337668762) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551912243818 a172337668762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172337670298 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337670298) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_1032 RUPResearch.KernelBase.u551911850602 a172337670298 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172337668250 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172337668250 a172337701018 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337701018) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u551912243818 a172337701018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172337799322 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337799322) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u551912243818 a172337799322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172338192538 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172338192538) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_1032 RUPResearch.KernelBase.u551911850602 a172338192538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172337668250 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172337668250 a172346056858 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172346056858) ((3,3),true) ((4,3),true) (good_php_transport p5_04213 p4_1302 RUPResearch.KernelBase.u551912243818 a172346056858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172371222682 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172371222682) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u551912243818 a172371222682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172471885978 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172471885978) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1032 RUPResearch.KernelBase.u551911850602 a172471885978 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172337668250 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172337668250 a174485151898 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174485151898) ((2,3),true) ((4,3),true) (good_php_transport p5_04312 p4_1302 RUPResearch.KernelBase.u551912243818 a174485151898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a457961414810 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961414810) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u689889647210 a457961414810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172337668250 a172337668250 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172337668250 a172337668250 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172337668250 a726422135450 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a146567864474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567864986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567866522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567897242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567995546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146568388762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146576253082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146601418906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146702082202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a148715348122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r131 : RobS (insert first (PHP 5 4)) 1 (↑a146567864474 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146567864474 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146567864474 a146567864986 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a146567864474 a146567864474 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864986 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567866522 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567866522) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u551912243818 a146567866522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567897242 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567897242) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u551912243818 a146567897242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567995546 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567995546) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u551911850602 a146567995546 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146568388762 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146568388762) ((2,3),true) ((3,3),true) (good_php_transport p5_04213 p4_0132 RUPResearch.KernelBase.u551912243818 a146568388762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146576253082 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146576253082) ((3,3),true) ((4,1),true) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u551912243818 a146576253082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146601418906 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601418906) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u551911850602 a146601418906 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146702082202 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146702082202) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0132 RUPResearch.KernelBase.u551912243818 a146702082202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a148715348122 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148715348122) ((2,3),true) ((4,1),true) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u551912243818 a148715348122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a457961414810 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961414810) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u689889647210 a457961414810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a713638291610 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a725883159170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883161218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883167362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883191938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r132 : RobS (insert first (PHP 5 4)) 1 (↑a725883159170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a725883159170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a725883159170 a726422135450 (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a725883159170 a725883159170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159170 a726422135450 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a726017903270 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a725883159170 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159170 a725883159170 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159170 a725883161218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883161218) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_1320 RUPResearch.KernelBase.u551912243818 a725883161218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a725883167362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883167362) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_2310 RUPResearch.KernelBase.u551912243818 a725883167362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a725883191938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883191938) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_3120 RUPResearch.KernelBase.u551911850602 a725883191938 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a725883159170 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159170 a725883683458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883683458) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_1320 RUPResearch.KernelBase.u551912243818 a725883683458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a725885256322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885256322) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_2310 RUPResearch.KernelBase.u551912243818 a725885256322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a725891547778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891547778) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_3120 RUPResearch.KernelBase.u551911850602 a725891547778 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a725883159170 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159170 a726017376898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017376898) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_1320 RUPResearch.KernelBase.u551912243818 a726017376898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a726420030082 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420030082) ((2,3),true) ((3,3),true) (good_php_transport p5_43012 p4_2310 RUPResearch.KernelBase.u551912243818 a726420030082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159170 a728030642818 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030642818) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_3120 RUPResearch.KernelBase.u551911850602 a728030642818 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a725883159170 a725883159170 ((4,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159170 a725883159170 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159170 a725883159170 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159170 a725883159170 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a37145282696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145283208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145290888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145315464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

theorem r133 : RobS (insert first (PHP 5 4)) 1 (↑a37145282696 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a37145282696 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a37145282696 a174586341530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((2,3),true) ((4,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a37145282696 a174586341530 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((2,3),true) ((4,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37145282696 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282696 a45735348905 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((2,3),true) ((4,2),true) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37145282696 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282696 a37145283208 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145283208) ((2,3),true) ((4,2),true) (good_php_transport p5_31024 p4_0321 RUPResearch.KernelBase.u551912243818 a37145283208 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37145282696 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282696 a37145290888 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145290888) ((2,3),true) ((4,2),true) (good_php_transport p5_31024 p4_2301 RUPResearch.KernelBase.u551912243818 a37145290888 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37145315464 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145315464) ((2,3),true) ((4,2),true) (good_php_transport p5_30124 p4_3021 RUPResearch.KernelBase.u551911850602 a37145315464 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37145413768 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37145413768) ((2,3),true) ((4,2),true) (good_php_transport p5_32014 p4_0321 RUPResearch.KernelBase.u551912243818 a37145413768 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37145282696 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282696 a37147379848 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37147379848) ((2,3),true) ((4,2),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u551912243818 a37147379848 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37153671304 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37153671304) ((4,2),true) ((4,3),true) (good_php_transport p5_30214 p4_3021 RUPResearch.KernelBase.u551911850602 a37153671304 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37145282696 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a37145282696 a37145282696 ((3,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282696 a37145282696 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282696 a37145282696 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282696 a45735217288 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735217288) ((2,3),true) ((4,2),true) (good_php_transport p5_34012 p4_0321 RUPResearch.KernelBase.u551912243818 a45735217288 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a37145282696 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282696 a174584236168 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584236168) ((2,3),true) ((4,3),true) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u551912243818 a174584236168 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37145282696 a586901096584 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901096584) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_3021 RUPResearch.KernelBase.u551911850602 a586901096584 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a11425415810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425424002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r134 : RobS (insert first (PHP 5 4)) 1 (↑a11425415810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11425415810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415810 a148866474650 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a148866474650 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a45785680550 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((2,3),true) ((4,2),true) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425417858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425417858) ((2,3),true) ((4,1),true) (good_php_transport p5_31024 p4_1320 RUPResearch.KernelBase.u551912243818 a11425417858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425424002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425424002) ((2,3),true) ((4,1),true) (good_php_transport p5_31024 p4_2310 RUPResearch.KernelBase.u551912243818 a11425424002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425448578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425448578) ((2,3),true) ((4,1),true) (good_php_transport p5_30124 p4_3120 RUPResearch.KernelBase.u551911850602 a11425448578 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425940098 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425940098) ((2,3),true) ((4,1),true) (good_php_transport p5_32014 p4_1320 RUPResearch.KernelBase.u551912243818 a11425940098 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11427512962 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512962) ((2,3),true) ((4,1),true) (good_php_transport p5_32014 p4_2310 RUPResearch.KernelBase.u551912243818 a11427512962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11433804418 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433804418) ((4,1),true) ((4,2),true) (good_php_transport p5_30214 p4_3120 RUPResearch.KernelBase.u551911850602 a11433804418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11425415810 a11425415810 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a45785154178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154178) ((2,3),true) ((4,2),true) (good_php_transport p5_34012 p4_1320 RUPResearch.KernelBase.u551912243818 a45785154178 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a148864369282 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369282) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2310 RUPResearch.KernelBase.u551912243818 a148864369282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a561181229698 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229698) ((2,3),true) ((4,1),true) (good_php_transport p5_30412 p4_3120 RUPResearch.KernelBase.u551911850602 a561181229698 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a140125413530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125414042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125415578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125446298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125544602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125937818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140133802138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

theorem r135 : RobS (insert first (PHP 5 4)) 1 (↑a140125413530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a140125413530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140125413530 a140125414042 (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125414042) ((2,3),true) ((4,1),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u551912243818 a140125414042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140125413530 a140125413530 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125414042 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125414042) ((2,3),true) ((4,1),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u551912243818 a140125414042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125415578 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125415578) ((2,3),true) ((4,1),true) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u551912243818 a140125415578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125446298 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125446298) ((2,3),true) ((4,1),true) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u551911850602 a140125446298 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125544602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125544602) ((2,3),true) ((4,1),true) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u551912243818 a140125544602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125937818 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125937818) ((2,3),true) ((4,1),true) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u551912243818 a140125937818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140133802138 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133802138) ((4,1),true) ((4,3),true) (good_php_transport p5_02314 p4_3012 RUPResearch.KernelBase.u551911850602 a140133802138 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a174586341530 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((2,3),true) ((4,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a148866474650 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a148715348122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148715348122) ((2,3),true) ((4,1),true) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u551912243818 a148715348122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a174485151898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174485151898) ((2,3),true) ((4,3),true) (good_php_transport p5_04312 p4_1302 RUPResearch.KernelBase.u551912243818 a174485151898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a689881227418 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689881227418) ((2,3),true) ((4,1),true) (good_php_transport p5_03412 p4_3012 RUPResearch.KernelBase.u551911850602 a689881227418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a584250296486 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584250296998 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584250304678 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584250329254 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584250427558 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584252393638 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false),((4,3),false)}

def a584258685094 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584283850918 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a584787167398 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a586397780134 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r136 : RobS (insert first (PHP 5 4)) 1 (↑a584250296486 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a584250296486 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584250296486 a584250296998 (by decide +kernel) (good_php_insert_witness (C := first) (U := a584250296998) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0321 RUPResearch.KernelBase.u551912243818 a584250296998 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584250296486 a584250296486 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a584250296486 a584250296486 ((0,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584250296486 a584250296486 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584250296486 a584250296486 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584250296486 a584250296998 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584250296998) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0321 RUPResearch.KernelBase.u551912243818 a584250296998 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584250296486 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584250296486 a584250304678 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584250304678) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2301 RUPResearch.KernelBase.u551912243818 a584250304678 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584250329254 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584250329254) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3021 RUPResearch.KernelBase.u551911850602 a584250329254 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584250427558 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584250427558) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0321 RUPResearch.KernelBase.u551912243818 a584250427558 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584250296486 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584250296486 a584252393638 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584252393638) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2301 RUPResearch.KernelBase.u551912243818 a584252393638 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584258685094 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584258685094) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3021 RUPResearch.KernelBase.u551911850602 a584258685094 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584283850918 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584283850918) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0321 RUPResearch.KernelBase.u551912243818 a584283850918 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584250296486 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584250296486 a584787167398 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584787167398) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2301 RUPResearch.KernelBase.u551912243818 a584787167398 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a586397780134 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397780134) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3021 RUPResearch.KernelBase.u551911850602 a586397780134 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a662098684070 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662098684070) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u689889647210 a662098684070 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584250296486 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584250296486 a726017903270 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584250296486 a584250296486 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a725883159074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883161122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883167266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883191842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726017903142 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r137 : RobS (insert first (PHP 5 4)) 1 (↑a725883159074 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a725883159074 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a725883159074 a726017903142 (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903142) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_1320 u561055433322 a726017903142 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a725883159074 a725883159074 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a725883159074 a726017903142 ((0,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903142) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_1320 u561055433322 a726017903142 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a725883159074 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159074 a726017903270 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a725883159074 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159074 a725883161122 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883161122) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_1230 RUPResearch.KernelBase.u551912243818 a725883161122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a725883167266 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883167266) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2130 RUPResearch.KernelBase.u551911850602 a725883167266 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a725883191842 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883191842) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2310 RUPResearch.KernelBase.u551912243818 a725883191842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a725883159074 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159074 a725883683362 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883683362) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_1230 RUPResearch.KernelBase.u551912243818 a725883683362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a725885256226 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885256226) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_2130 RUPResearch.KernelBase.u551911850602 a725885256226 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a725891547682 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891547682) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_2310 RUPResearch.KernelBase.u551912243818 a725891547682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a725883159074 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159074 a726017376802 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017376802) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_1230 RUPResearch.KernelBase.u551912243818 a726017376802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a726420029986 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420029986) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_2130 RUPResearch.KernelBase.u551911850602 a726420029986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159074 a728030642722 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030642722) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_2310 RUPResearch.KernelBase.u551912243818 a728030642722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a725883159074 a725883159074 ((4,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159074 a725883159074 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159074 a725883159074 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159074 a725883159074 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a171933436070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933436582 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933444262 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933468838 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933567142 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171935533222 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false),((4,2),false)}

def a171941824678 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171966990502 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a172470306982 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a174080919718 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r138 : RobS (insert first (PHP 5 4)) 1 (↑a171933436070 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a171933436070 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171933436070 a171933436582 (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933436582) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0231 RUPResearch.KernelBase.u551912243818 a171933436582 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171933436070 a171933436070 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a171933436070 a171933436070 ((0,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171933436070 a171933436070 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171933436070 a171933436070 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171933436070 a171933436582 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933436582) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0231 RUPResearch.KernelBase.u551912243818 a171933436582 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a171933436070 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171933436070 a171933444262 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933444262) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2031 RUPResearch.KernelBase.u551911850602 a171933444262 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a171933468838 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933468838) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u551912243818 a171933468838 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a171933567142 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933567142) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0231 RUPResearch.KernelBase.u551912243818 a171933567142 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a171933436070 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171933436070 a171935533222 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171935533222) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2031 RUPResearch.KernelBase.u551911850602 a171935533222 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a171941824678 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171941824678) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_2301 RUPResearch.KernelBase.u551912243818 a171941824678 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a171966990502 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171966990502) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0231 RUPResearch.KernelBase.u551912243818 a171966990502 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a171933436070 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171933436070 a172470306982 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172470306982) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2031 RUPResearch.KernelBase.u551911850602 a172470306982 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a174080919718 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174080919718) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2301 RUPResearch.KernelBase.u551912243818 a174080919718 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a457557182630 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171933436070 a171933436070 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171933436070 a171933436070 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171933436070 a726017903270 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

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

theorem r139 : RobS (insert first (PHP 5 4)) 1 (↑a558379434665 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a558379434665 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558379434665 a558379436713 (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a558379434665 a558379434665 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379436713 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379442857 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379442857) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2310 RUPResearch.KernelBase.u551912243818 a558379442857 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379467433 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379467433) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3120 RUPResearch.KernelBase.u551911850602 a558379467433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379958953 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379958953) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1320 RUPResearch.KernelBase.u551912243818 a558379958953 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558381531817 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558381531817) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2310 RUPResearch.KernelBase.u551912243818 a558381531817 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558387823273 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558387823273) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3120 RUPResearch.KernelBase.u551911850602 a558387823273 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558513652393 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558513652393) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u551912243818 a558513652393 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558916305577 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558916305577) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2310 RUPResearch.KernelBase.u551912243818 a558916305577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a560526918313 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526918313) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3120 RUPResearch.KernelBase.u551911850602 a560526918313 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a661997626025 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a661997626025) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_1302 RUPResearch.KernelBase.u689889647210 a661997626025 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a713133001385 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((4,1),true) ((4,1),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146062574249 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062576297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062582441 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062607017 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146063098537 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146064671401 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146070962857 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146196791977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a146599445161 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a148210057897 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r140 : RobS (insert first (PHP 5 4)) 1 (↑a146062574249 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146062574249 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146062574249 a146062576297 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a146062574249 a146062574249 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062576297 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062582441 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062582441) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2130 RUPResearch.KernelBase.u551911850602 a146062582441 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062607017 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062607017) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2310 RUPResearch.KernelBase.u551912243818 a146062607017 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146063098537 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146063098537) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u551912243818 a146063098537 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146064671401 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146064671401) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2130 RUPResearch.KernelBase.u551911850602 a146064671401 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146070962857 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146070962857) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_2310 RUPResearch.KernelBase.u551912243818 a146070962857 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146196791977 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146196791977) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551912243818 a146196791977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146599445161 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599445161) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2130 RUPResearch.KernelBase.u551911850602 a146599445161 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a148210057897 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148210057897) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2310 RUPResearch.KernelBase.u551912243818 a148210057897 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a457456124585 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457456124585) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_1203 RUPResearch.KernelBase.u689889647210 a457456124585 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a713133001385 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((4,1),true) ((4,1),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a725883159050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883161098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883167242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883191818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726422135322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r141 : RobS (insert first (PHP 5 4)) 1 (↑a725883159050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a725883159050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a725883159050 a726422135322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135322) ((2,3),true) ((3,3),true) (good_php_transport p5_41203 p4_2310 u561055433322 a726422135322 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a725883159050 a725883159050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159050 a725883159050 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a725883159050 a726422135322 ((0,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135322) ((2,3),true) ((3,3),true) (good_php_transport p5_41203 p4_2310 u561055433322 a726422135322 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a726422135450 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a725883159050 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159050 a725883161098 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883161098) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_1230 RUPResearch.KernelBase.u551911850602 a725883161098 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a725883167242 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883167242) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_1230 RUPResearch.KernelBase.u551912243818 a725883167242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a725883191818 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883191818) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_1320 RUPResearch.KernelBase.u551912243818 a725883191818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a725883159050 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159050 a725883683338 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725883683338) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1230 RUPResearch.KernelBase.u551911850602 a725883683338 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a725885256202 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885256202) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1230 RUPResearch.KernelBase.u551912243818 a725885256202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a725891547658 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891547658) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_1320 RUPResearch.KernelBase.u551912243818 a725891547658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a725883159050 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159050 a726017376778 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017376778) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_1230 RUPResearch.KernelBase.u551911850602 a726017376778 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a726420029962 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420029962) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_1230 RUPResearch.KernelBase.u551912243818 a726420029962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725883159050 a728030642698 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030642698) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_1320 RUPResearch.KernelBase.u551912243818 a728030642698 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a725883159050 a725883159050 ((4,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159050 a725883159050 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159050 a725883159050 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159050 a725883159050 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a43084417190 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084417702 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084425382 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084449958 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084548262 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43086514342 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),false)}

def a43092805798 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117971622 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43621288102 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45231900838 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r142 : RobS (insert first (PHP 5 4)) 1 (↑a43084417190 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a43084417190 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a43084417190 a43084417702 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084417702) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0231 RUPResearch.KernelBase.u551911850602 a43084417702 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a43084417190 a43084417190 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a43084417190 a43084417190 ((0,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43084417190 a43084417190 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43084417190 a43084417190 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43084417190 a43084417702 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084417702) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0231 RUPResearch.KernelBase.u551911850602 a43084417702 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a43084417190 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43084417190 a43084425382 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084425382) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0231 RUPResearch.KernelBase.u551912243818 a43084425382 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a43084449958 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084449958) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0321 RUPResearch.KernelBase.u551912243818 a43084449958 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a43084548262 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084548262) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0231 RUPResearch.KernelBase.u551911850602 a43084548262 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a43084417190 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43084417190 a43086514342 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43086514342) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0231 RUPResearch.KernelBase.u551912243818 a43086514342 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a43092805798 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43092805798) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_0321 RUPResearch.KernelBase.u551912243818 a43092805798 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a43117971622 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117971622) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0231 RUPResearch.KernelBase.u551911850602 a43117971622 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a43084417190 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43084417190 a43621288102 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43621288102) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0231 RUPResearch.KernelBase.u551912243818 a43621288102 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a45231900838 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45231900838) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0321 RUPResearch.KernelBase.u551912243818 a45231900838 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a43084417190 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43084417190 a43084417190 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43084417190 a457557182630 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43084417190 a662098684070 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662098684070) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u689889647210 a662098684070 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a42983359145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983361193 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983367337 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983391913 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983883433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a42985456297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false),((4,1),false)}

def a42991747753 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a43117576873 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43520230057 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a45130842793 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r143 : RobS (insert first (PHP 5 4)) 1 (↑a42983359145 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a42983359145 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42983359145 a42983361193 (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983361193) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551911850602 a42983361193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a42983359145 a42983359145 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a42983359145 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a42983359145 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a42983359145 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a42983359145 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a42983361193 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983361193) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551911850602 a42983361193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a42983367337 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983367337) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1230 RUPResearch.KernelBase.u551912243818 a42983367337 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a42983391913 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983391913) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1320 RUPResearch.KernelBase.u551912243818 a42983391913 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a42983359145 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a42983883433 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983883433) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u551911850602 a42983883433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a42985456297 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42985456297) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1230 RUPResearch.KernelBase.u551912243818 a42985456297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a42991747753 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42991747753) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_1320 RUPResearch.KernelBase.u551912243818 a42991747753 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a42983359145 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a43117576873 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117576873) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551911850602 a43117576873 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a43520230057 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43520230057) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_1230 RUPResearch.KernelBase.u551912243818 a43520230057 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a45130842793 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45130842793) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_1320 RUPResearch.KernelBase.u551912243818 a45130842793 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a42983359145 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a42983359145 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983359145 a457456124585 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457456124585) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_1203 RUPResearch.KernelBase.u689889647210 a457456124585 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42983359145 a661997626025 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a661997626025) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_1302 RUPResearch.KernelBase.u689889647210 a661997626025 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

#print axioms r143

end RUPResearch.KernelDominance6
