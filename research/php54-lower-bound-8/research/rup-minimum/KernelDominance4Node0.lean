import KernelDominance4Data

namespace RUPResearch.KernelDominance4

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a43117445120 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117447168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117453312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117477888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117576192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117969408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43119542272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43125833728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a457860751520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a663213875360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r0 : RobS (insert first (PHP 5 4)) 1 (↑a43117445120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a43117445120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a43117445120 a43117445122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445122) ((3,3),false) ((4,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u133642 a43117445122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a43117445120 a43117445122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445122) ((3,3),false) ((4,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u133642 a43117445122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445128 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445128) ((3,3),false) ((4,2),true) (good_php_transport p5_34012 p4_1023 RUPResearch.KernelBase.u133642 a43117445128 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445152 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445152) ((3,3),false) ((4,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u2099722 a43117445152 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445248) ((3,3),false) ((4,2),true) (good_php_transport p5_34012 p4_0132 RUPResearch.KernelBase.u2099722 a43117445248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445632) ((3,3),false) ((4,2),true) (good_php_transport p5_34102 p4_0123 RUPResearch.KernelBase.u133642 a43117445632 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117447168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117447168) ((3,3),false) ((4,2),true) (good_php_transport p5_34102 p4_1023 RUPResearch.KernelBase.u133642 a43117447168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117453312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117453312) ((3,3),false) ((4,2),true) (good_php_transport p5_34102 p4_0123 RUPResearch.KernelBase.u2099722 a43117453312 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117477888 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117477888) ((3,3),false) ((4,2),true) (good_php_transport p5_34102 p4_0132 RUPResearch.KernelBase.u2099722 a43117477888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117576192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117576192) ((3,3),false) ((4,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u133642 a43117576192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117969408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117969408) ((3,3),false) ((4,2),true) (good_php_transport p5_34201 p4_1023 RUPResearch.KernelBase.u133642 a43117969408 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43119542272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43119542272) ((3,3),false) ((4,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u2099722 a43119542272 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43125833728 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43125833728) ((3,3),false) ((4,2),true) (good_php_transport p5_34201 p4_0132 RUPResearch.KernelBase.u2099722 a43125833728 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a663213875360 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663213875360) ((4,2),true) ((4,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u689889647210 a663213875360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a457860751520 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((3,3),false) ((3,3),false) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a457860751520 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((3,3),false) ((3,3),false) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a663213875360 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663213875360) ((4,2),true) ((4,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u689889647210 a663213875360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a558345748610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345749122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,0),false),((4,3),false)}

def a558345879682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,0),false),((4,3),false)}

def a558346272898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,0),false),((4,3),false)}

def a558354137218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558379303042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558479966338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,0),false),((4,3),false)}

def a560493232258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a662098684070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713638291610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r1 : RobS (insert first (PHP 5 4)) 1 (↑a558345748610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a558345748610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748610 a713638291610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a713638291610 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a662098684070 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662098684070) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u689889647210 a662098684070 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a558345749122 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345749122) ((3,3),false) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u133642 a558345749122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345750658 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345750658) ((3,3),false) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u2099722 a558345750658 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345756802 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345756802) ((3,3),false) ((4,1),true) (good_php_transport p5_04123 p4_0321 RUPResearch.KernelBase.u2099722 a558345756802 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345781378 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345781378) ((3,3),false) ((4,1),true) (good_php_transport p5_04123 p4_3012 RUPResearch.KernelBase.u133642 a558345781378 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345879682 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345879682) ((3,3),false) ((4,1),true) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u133642 a558345879682 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558346272898 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558346272898) ((3,3),false) ((4,1),true) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u2099722 a558346272898 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558347845762 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347845762) ((3,3),false) ((4,1),true) (good_php_transport p5_04213 p4_0321 RUPResearch.KernelBase.u2099722 a558347845762 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558354137218 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354137218) ((3,3),false) ((4,1),true) (good_php_transport p5_04213 p4_3012 RUPResearch.KernelBase.u133642 a558354137218 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558379303042 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379303042) ((3,3),false) ((4,1),true) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u133642 a558379303042 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558479966338 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558479966338) ((3,3),false) ((4,1),true) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u2099722 a558479966338 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558882619522 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882619522) ((3,3),false) ((4,1),true) (good_php_transport p5_04312 p4_0321 RUPResearch.KernelBase.u2099722 a558882619522 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a560493232258 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560493232258) ((3,3),false) ((3,3),false) (good_php_transport p5_04312 p4_3012 RUPResearch.KernelBase.u133642 a560493232258 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a662098684070 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662098684070) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u689889647210 a662098684070 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a713638291610 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a42949672970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,1),false)}

def a42949673482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,0),false),((4,1),false)}

def a42949675018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,0),false),((4,1),false)}

def a42949681162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,0),false),((4,1),false)}

def a42949705738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,0),false),((4,1),false)}

def a42949804042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,0),false),((4,1),false)}

def a42950197258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,0),false),((4,1),false)}

def a42951770122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,0),false),((4,1),false)}

def a42958061578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,0),false),((4,1),false)}

def a42983227402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a43083890698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43486543882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45097156618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,0),false),((4,1),false)}

def a457961414810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a664119844970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r2 : RobS (insert first (PHP 5 4)) 1 (↑a42949672970 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a42949672970 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42949672970 a664119844970 (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((3,3),false) ((3,3),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42949672970 a42949672970 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672970 a42949672970 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672970 a664119844970 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((3,3),false) ((3,3),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a457961414810 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961414810) ((3,3),false) ((3,3),false) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u689889647210 a457961414810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949673482 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949673482) ((3,3),false) ((4,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u133642 a42949673482 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949675018 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949675018) ((3,3),false) ((4,2),true) (good_php_transport p5_04123 p4_1023 RUPResearch.KernelBase.u133642 a42949675018 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949681162 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949681162) ((3,3),false) ((4,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u2099722 a42949681162 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949705738 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949705738) ((3,3),false) ((4,2),true) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u2099722 a42949705738 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949804042 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949804042) ((3,3),false) ((4,2),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u133642 a42949804042 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42950197258 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950197258) ((3,3),false) ((4,2),true) (good_php_transport p5_04213 p4_1023 RUPResearch.KernelBase.u133642 a42950197258 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42951770122 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42951770122) ((3,3),false) ((4,2),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u2099722 a42951770122 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42958061578 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42958061578) ((3,3),false) ((4,2),true) (good_php_transport p5_04213 p4_0132 RUPResearch.KernelBase.u2099722 a42958061578 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42983227402 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983227402) ((3,3),false) ((4,2),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u133642 a42983227402 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a43083890698 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43083890698) ((3,3),false) ((4,2),true) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u133642 a43083890698 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a43486543882 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43486543882) ((3,3),false) ((4,2),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u2099722 a43486543882 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a45097156618 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097156618) ((3,3),false) ((3,3),false) (good_php_transport p5_04312 p4_0132 RUPResearch.KernelBase.u2099722 a45097156618 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949672970 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672970 a42949672970 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672970 a457961414810 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961414810) ((3,3),false) ((3,3),false) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u689889647210 a457961414810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a664119844970 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((3,3),false) ((3,3),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a167772170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false)}

def a167772682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,0),false),((3,1),false)}

def a167903242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a168296458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a169869322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a8757706762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a34527510538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606725642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923586058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,3),false)}

def a688983679130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

def a689788985450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r3 : RobS (insert first (PHP 5 4)) 1 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772170 a689788985450 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,3),false) ((3,3),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a689788985450 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,3),false) ((3,3),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((4,0),true) ((4,1),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167772682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167772682) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u133642 a167772682 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167774218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167774218) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_1023 RUPResearch.KernelBase.u133642 a167774218 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167780362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167780362) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2099722 a167780362 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167804938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167804938) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_0132 RUPResearch.KernelBase.u2099722 a167804938 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167903242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167903242) ((3,3),false) ((4,0),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u133642 a167903242 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a168296458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168296458) ((3,3),false) ((4,0),true) (good_php_transport p5_03214 p4_1023 RUPResearch.KernelBase.u133642 a168296458 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a169869322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a169869322) ((3,3),false) ((4,0),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2099722 a169869322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a176160778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176160778) ((3,3),false) ((4,0),true) (good_php_transport p5_03214 p4_0132 RUPResearch.KernelBase.u2099722 a176160778 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((4,0),true) ((4,1),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a689788985450 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,3),false) ((3,3),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a8757706762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757706762) ((3,3),false) ((4,1),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u133642 a8757706762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a34527510538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34527510538) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u133642 a34527510538 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a137606725642 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606725642) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2099722 a137606725642 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a549923586058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923586058) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u2099722 a549923586058 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a33410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false)}

def a164482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false)}

def a557698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,1),false)}

def a2130562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,2),false)}

def a8422018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,3),false)}

def a33587842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((3,0),false)}

def a134251138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((3,1),false)}

def a536904322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((3,2),false)}

def a2147517058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((3,3),false)}

def a8589968002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((4,0),false)}

def a34359771778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((4,1),false)}

def a137438986882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((4,2),false)}

def a172472441510 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172472444570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a549755847298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((4,3),false)}

theorem r4 : RobS (insert first (PHP 5 4)) 1 (↑a33410 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a33410 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33410 a172472444570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33410 a33410 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a172472444570 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a172472441510 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((3,3),false) ((4,0),true) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33410 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a33410 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a172472441510 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((3,3),false) ((4,0),true) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a172472444570 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33410 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a164482 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a164482) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u133642 a164482 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a557698 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a557698) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u2099722 a557698 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a2130562 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2130562) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0321 RUPResearch.KernelBase.u2099722 a2130562 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a8422018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8422018) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u133642 a8422018 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33587842 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33587842) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u133642 a33587842 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a134251138 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134251138) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u2099722 a134251138 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a536904322 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536904322) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0321 RUPResearch.KernelBase.u2099722 a536904322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a2147517058 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147517058) ((3,3),false) ((3,3),false) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u133642 a2147517058 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a8589968002 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589968002) ((3,3),false) ((4,1),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u133642 a8589968002 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a34359771778 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359771778) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u2099722 a34359771778 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a137438986882 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438986882) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_0321 RUPResearch.KernelBase.u2099722 a137438986882 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a549755847298 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755847298) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u133642 a549755847298 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false)}

def a133642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false)}

def a526858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false)}

def a2099722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,2),false)}

def a8391178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,3),false)}

def a33557002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((3,0),false)}

def a134220298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((3,1),false)}

def a536873482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((3,2),false)}

def a2147486218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((3,3),false)}

def a8589937162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((4,0),false)}

def a34359740938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((4,1),false)}

def a137438956042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((4,2),false)}

def a549755816458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((4,3),false)}

def a689889634970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689889647210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r5 : RobS (insert first (PHP 5 4)) 1 (↑a2570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2570 a689889647210 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,3),false) ((3,3),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2570 a2570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a2570 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a689889647210 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,3),false) ((3,3),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a689889634970 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((3,3),false) ((3,3),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2570 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a2570 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a689889634970 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((3,3),false) ((3,3),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a689889647210 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,3),false) ((3,3),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a133642 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a133642) ((3,3),false) ((4,0),true) RUPResearch.KernelBase.good133642 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a526858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a526858) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u133642 a526858 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2099722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2099722) ((3,3),false) ((4,0),true) RUPResearch.KernelBase.good2099722 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a8391178 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8391178) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u2099722 a8391178 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a33557002 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33557002) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u133642 a33557002 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a134220298 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134220298) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u133642 a134220298 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a536873482 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536873482) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u2099722 a536873482 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2147486218 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147486218) ((3,3),false) ((3,3),false) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u2099722 a2147486218 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a8589937162 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589937162) ((3,3),false) ((4,1),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u133642 a8589937162 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a34359740938 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359740938) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u133642 a34359740938 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a137438956042 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438956042) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u2099722 a137438956042 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a549755816458 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755816458) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u2099722 a549755816458 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a137573203970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573203978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573204002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573204098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573204482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573206018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573212162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573335042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573728258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575301122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false),((4,2),false)}

def a137581592578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137606758402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138110074882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720687618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a146163138562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a171932942338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a687329017858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r6 : RobS (insert first (PHP 5 4)) 1 (↑a137573203970 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137573203970 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573203970 a137573203978 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573203978) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u2149581322 a137573203978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a137573203978 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573203978) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u2149581322 a137573203978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204002 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204002) ((3,3),false) ((4,0),true) (good_php_transport p5_04312 p4_2013 RUPResearch.KernelBase.u2149581322 a137573204002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204098 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204098) ((3,3),false) ((4,0),true) (good_php_transport p5_01342 p4_3012 RUPResearch.KernelBase.u2149581322 a137573204098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204482 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204482) ((3,3),false) ((4,0),true) (good_php_transport p5_10342 p4_0312 RUPResearch.KernelBase.u2149581322 a137573204482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573206018 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573206018) ((3,3),false) ((4,0),true) (good_php_transport p5_13042 p4_1302 RUPResearch.KernelBase.u2149581322 a137573206018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573212162 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573212162) ((3,3),false) ((4,0),true) (good_php_transport p5_14032 p4_2301 RUPResearch.KernelBase.u2149581322 a137573212162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a137573335042 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335042) ((3,3),false) ((4,0),true) (good_php_transport p5_02341 p4_0123 RUPResearch.KernelBase.u550293209602 a137573335042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573728258 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573728258) ((3,3),false) ((4,0),true) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u550293209602 a137573728258 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137575301122 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137575301122) ((3,3),false) ((4,0),true) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u550293209602 a137575301122 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137581592578 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581592578) ((3,3),false) ((4,0),true) (good_php_transport p5_12034 p4_3012 RUPResearch.KernelBase.u550293209602 a137581592578 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137606758402 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606758402) ((3,3),false) ((4,0),true) (good_php_transport p5_30412 p4_0123 RUPResearch.KernelBase.u2149581322 a137606758402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a138110074882 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110074882) ((3,3),false) ((4,0),true) (good_php_transport p5_34012 p4_2103 RUPResearch.KernelBase.u2149581322 a138110074882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a139720687618 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720687618) ((3,3),false) ((3,3),false) (good_php_transport p5_31042 p4_3102 RUPResearch.KernelBase.u2149581322 a139720687618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a146163138562 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163138562) ((3,3),false) ((4,1),true) (good_php_transport p5_40312 p4_0213 RUPResearch.KernelBase.u2149581322 a146163138562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a171932942338 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171932942338) ((3,3),false) ((4,0),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u2149581322 a171932942338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a687329017858 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687329017858) ((3,3),false) ((4,0),true) (good_php_transport p5_41032 p4_3201 RUPResearch.KernelBase.u2149581322 a687329017858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a550292686850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292686858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292686882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292686978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292687362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292695042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,2),false),((4,3),false)}

def a550292719618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false),((4,3),false)}

def a550292817922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550293211138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550294784002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301075458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326241282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a550426904578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,2),false),((4,3),false)}

def a552440170498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a558882621442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652425218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a687731640322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r7 : RobS (insert first (PHP 5 4)) 1 (↑a550292686850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a550292686850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292686850 a550292686858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686858) ((3,3),false) ((4,0),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u2149581322 a550292686858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a550292686858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686858) ((3,3),false) ((4,0),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u2149581322 a550292686858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686882) ((3,3),false) ((4,0),true) (good_php_transport p5_03142 p4_2013 RUPResearch.KernelBase.u2149581322 a550292686882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686978) ((3,3),false) ((4,0),true) (good_php_transport p5_04132 p4_3012 RUPResearch.KernelBase.u2149581322 a550292686978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292687362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292687362) ((3,3),false) ((4,0),true) (good_php_transport p5_10342 p4_0123 RUPResearch.KernelBase.u2149581322 a550292687362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a550292695042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292695042) ((3,3),false) ((4,0),true) (good_php_transport p5_13042 p4_2103 RUPResearch.KernelBase.u2149581322 a550292695042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292719618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292719618) ((3,3),false) ((4,0),true) (good_php_transport p5_14032 p4_3102 RUPResearch.KernelBase.u2149581322 a550292719618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292817922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292817922) ((3,3),false) ((4,0),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u550293209602 a550292817922 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550293211138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293211138) ((3,3),false) ((4,0),true) (good_php_transport p5_12034 p4_1023 RUPResearch.KernelBase.u550293209602 a550293211138 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550294784002 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294784002) ((3,3),false) ((4,0),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u550293209602 a550294784002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550301075458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301075458) ((3,3),false) ((4,0),true) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u550293209602 a550301075458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550326241282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326241282) ((3,3),false) ((4,0),true) (good_php_transport p5_30142 p4_0213 RUPResearch.KernelBase.u2149581322 a550326241282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550426904578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426904578) ((3,3),false) ((4,0),true) (good_php_transport p5_31042 p4_1203 RUPResearch.KernelBase.u2149581322 a550426904578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a552440170498 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440170498) ((3,3),false) ((3,3),false) (good_php_transport p5_34012 p4_3201 RUPResearch.KernelBase.u2149581322 a552440170498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a558882621442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882621442) ((3,3),false) ((4,1),true) (good_php_transport p5_40132 p4_0312 RUPResearch.KernelBase.u2149581322 a558882621442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a584652425218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652425218) ((3,3),false) ((4,0),true) (good_php_transport p5_41032 p4_1302 RUPResearch.KernelBase.u2149581322 a584652425218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a687731640322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687731640322) ((3,3),false) ((4,0),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u2149581322 a687731640322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137447344130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447352322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false),((4,2),false)}

def a137447376898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false),((4,2),false)}

def a137447475202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false),((4,2),false)}

def a137447868418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false),((4,2),false)}

def a137449441282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((4,2),false)}

def a137480898562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137581561858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137984215042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,2),false)}

def a139594827778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a146037278722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false),((4,2),false)}

def a171807082498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false),((4,2),false)}

def a687203158018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false),((4,3),false)}

theorem r8 : RobS (insert first (PHP 5 4)) 1 (↑a137447344130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137447344130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447344130 a137447344138 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344138) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u2149581322 a137447344138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137447344138 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344138) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u2149581322 a137447344138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344162 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344162) ((3,3),false) ((4,0),true) (good_php_transport p5_04123 p4_2013 RUPResearch.KernelBase.u2149581322 a137447344162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344258 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344258) ((3,3),false) ((4,0),true) (good_php_transport p5_02143 p4_3012 RUPResearch.KernelBase.u2149581322 a137447344258 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344642 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344642) ((3,3),false) ((4,0),true) (good_php_transport p5_10423 p4_0123 RUPResearch.KernelBase.u2149581322 a137447344642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137447352322 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447352322) ((3,3),false) ((4,0),true) (good_php_transport p5_14023 p4_2103 RUPResearch.KernelBase.u2149581322 a137447352322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447376898 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447376898) ((3,3),false) ((4,0),true) (good_php_transport p5_12043 p4_3102 RUPResearch.KernelBase.u2149581322 a137447376898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447475202 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447475202) ((3,3),false) ((4,0),true) (good_php_transport p5_20143 p4_0312 RUPResearch.KernelBase.u2149581322 a137447475202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447868418 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447868418) ((3,3),false) ((4,0),true) (good_php_transport p5_21043 p4_1302 RUPResearch.KernelBase.u2149581322 a137447868418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137449441282 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137449441282) ((3,3),false) ((4,0),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u2149581322 a137449441282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137480898562 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480898562) ((3,3),false) ((4,0),true) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u550293209602 a137480898562 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137581561858 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581561858) ((3,3),false) ((4,0),true) (good_php_transport p5_13042 p4_1023 RUPResearch.KernelBase.u550293209602 a137581561858 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137984215042 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137984215042) ((3,3),false) ((4,0),true) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u550293209602 a137984215042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a139594827778 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594827778) ((3,3),false) ((3,3),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u550293209602 a139594827778 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a146037278722 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146037278722) ((3,3),false) ((4,1),true) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u2149581322 a146037278722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a171807082498 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171807082498) ((3,3),false) ((4,0),true) (good_php_transport p5_41023 p4_1203 RUPResearch.KernelBase.u2149581322 a171807082498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a687203158018 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687203158018) ((3,3),false) ((4,0),true) (good_php_transport p5_42013 p4_3201 RUPResearch.KernelBase.u2149581322 a687203158018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549757913090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757921282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757945858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758044162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false),((4,3),false)}

def a549758437378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false),((4,3),false)}

def a549766301698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((4,3),false)}

def a549791467522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549892130818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a551905396738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,3),false)}

def a558347847682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false),((4,3),false)}

def a584117651458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false),((4,3),false)}

def a687196866562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false),((4,3),false)}

theorem r9 : RobS (insert first (PHP 5 4)) 1 (↑a549757913090 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549757913090 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757913090 a549757913098 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913098) ((3,3),false) ((4,0),true) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u2149581322 a549757913098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549757913098 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913098) ((3,3),false) ((4,0),true) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u2149581322 a549757913098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913122 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913122) ((3,3),false) ((4,0),true) (good_php_transport p5_02143 p4_2013 RUPResearch.KernelBase.u2149581322 a549757913122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913218 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913218) ((3,3),false) ((4,0),true) (good_php_transport p5_04123 p4_3012 RUPResearch.KernelBase.u2149581322 a549757913218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913602 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913602) ((3,3),false) ((4,0),true) (good_php_transport p5_10243 p4_0123 RUPResearch.KernelBase.u2149581322 a549757913602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549757921282 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757921282) ((3,3),false) ((4,0),true) (good_php_transport p5_12043 p4_2103 RUPResearch.KernelBase.u2149581322 a549757921282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757945858 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757945858) ((3,3),false) ((4,0),true) (good_php_transport p5_14023 p4_3102 RUPResearch.KernelBase.u2149581322 a549757945858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549758044162 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758044162) ((3,3),false) ((4,0),true) (good_php_transport p5_20143 p4_0213 RUPResearch.KernelBase.u2149581322 a549758044162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549758437378 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758437378) ((3,3),false) ((4,0),true) (good_php_transport p5_21043 p4_1203 RUPResearch.KernelBase.u2149581322 a549758437378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549766301698 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549766301698) ((3,3),false) ((4,0),true) (good_php_transport p5_24013 p4_3201 RUPResearch.KernelBase.u2149581322 a549766301698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549791467522 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791467522) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u550293209602 a549791467522 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549892130818 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892130818) ((3,3),false) ((4,0),true) (good_php_transport p5_13024 p4_1023 RUPResearch.KernelBase.u550293209602 a549892130818 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a550294784002 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294784002) ((3,3),false) ((4,0),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u550293209602 a550294784002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a551905396738 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551905396738) ((3,3),false) ((3,3),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a558347847682 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347847682) ((3,3),false) ((4,1),true) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u2149581322 a558347847682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a584117651458 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584117651458) ((3,3),false) ((4,0),true) (good_php_transport p5_41023 p4_1302 RUPResearch.KernelBase.u2149581322 a584117651458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a687196866562 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687196866562) ((3,3),false) ((4,0),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u2149581322 a687196866562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a560132554880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560132554882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560132554888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560132554912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560132555392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560132556928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560132563072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560132685952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560133079168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a560134652032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a714751903880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r10 : RobS (insert first (PHP 5 4)) 1 (↑a560132554880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a560132554880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560132554880 a560132554882 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132554882) ((4,1),true) ((4,2),true) (good_php_transport p5_30412 p4_0123 RUPResearch.KernelBase.u551911850602 a560132554882 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560132554880 a560132554882 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132554882) ((4,1),true) ((4,2),true) (good_php_transport p5_30412 p4_0123 RUPResearch.KernelBase.u551911850602 a560132554882 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560132554888 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132554888) ((4,1),true) ((4,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u551912243818 a560132554888 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560132554912 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132554912) ((4,1),true) ((4,2),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u551912243818 a560132554912 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560132554880 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560132554880 a560132555392 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132555392) ((4,1),true) ((4,2),true) (good_php_transport p5_31402 p4_0123 RUPResearch.KernelBase.u551911850602 a560132555392 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560132556928 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132556928) ((4,1),true) ((4,2),true) (good_php_transport p5_34102 p4_0123 RUPResearch.KernelBase.u551912243818 a560132556928 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560132563072 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132563072) ((4,1),true) ((4,2),true) (good_php_transport p5_34102 p4_0213 RUPResearch.KernelBase.u551912243818 a560132563072 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560132554880 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560132554880 a560132685952 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132685952) ((4,1),true) ((4,2),true) (good_php_transport p5_32401 p4_0123 RUPResearch.KernelBase.u551911850602 a560132685952 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560133079168 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560133079168) ((4,1),true) ((4,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u551912243818 a560133079168 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560134652032 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560134652032) ((4,1),true) ((4,2),true) (good_php_transport p5_34201 p4_0213 RUPResearch.KernelBase.u551912243818 a560134652032 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560132554880 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560132554880 a560132554880 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560132554880 a560132554880 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560132554880 a560132554880 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a560132554880 a560132554880 ((3,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560132554880 a560132554880 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560132554880 a663213875360 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663213875360) ((4,2),true) ((4,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u689889647210 a663213875360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a714751903880 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a714751903880) ((4,1),true) ((4,1),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u689889647210 a714751903880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560132554880 a560132554880 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

def a726422135450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r11 : RobS (insert first (PHP 5 4)) 1 (↑a687733743770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a687733743770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687733743770 a687733744282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a687733743770 a687733743770 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733744282 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733745818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733745818) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u551912243818 a687733745818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733776538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733776538) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u551911850602 a687733776538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733874842 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733874842) ((3,3),false) ((4,0),true) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u551912243818 a687733874842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687734268058 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687734268058) ((3,3),false) ((4,0),true) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u551912243818 a687734268058 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687742132378 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687742132378) ((3,3),false) ((4,0),true) (good_php_transport p5_02413 p4_3012 RUPResearch.KernelBase.u551911850602 a687742132378 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687767298202 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687767298202) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u551912243818 a687767298202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687867961498 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687867961498) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u551912243818 a687867961498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a689881227418 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689881227418) ((3,3),false) ((3,3),false) (good_php_transport p5_03412 p4_3012 RUPResearch.KernelBase.u551911850602 a689881227418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a713638291610 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a726422135450 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((4,0),true) ((4,0),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r12 : RobS (insert first (PHP 5 4)) 1 (↑a146567864474 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146567864474 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146567864474 a146567864986 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((3,3),false) ((4,1),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a146567864474 a146567864474 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864986 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((3,3),false) ((4,1),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567866522 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567866522) ((3,3),false) ((4,1),true) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u551912243818 a146567866522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567897242 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567897242) ((3,3),false) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u551912243818 a146567897242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567995546 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567995546) ((3,3),false) ((4,1),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u551911850602 a146567995546 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146568388762 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146568388762) ((3,3),false) ((4,1),true) (good_php_transport p5_04213 p4_0132 RUPResearch.KernelBase.u551912243818 a146568388762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146576253082 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146576253082) ((3,3),false) ((4,1),true) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u551912243818 a146576253082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146601418906 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601418906) ((3,3),false) ((4,1),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u551911850602 a146601418906 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146702082202 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146702082202) ((3,3),false) ((4,1),true) (good_php_transport p5_04312 p4_0132 RUPResearch.KernelBase.u551912243818 a146702082202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a148715348122 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148715348122) ((3,3),false) ((3,3),false) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u551912243818 a148715348122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a457961414810 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961414810) ((3,3),false) ((3,3),false) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u689889647210 a457961414810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a713638291610 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a551542620290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542620802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542622338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542628482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542751362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551543144578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551544717442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a585902358658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

def a585902885030 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

def a688981573762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

theorem r13 : RobS (insert first (PHP 5 4)) 1 (↑a551542620290 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551542620290 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551542620290 a688983679130 (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((4,0),true) ((4,1),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551542620290 a551542620290 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620290 a688983679130 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((4,0),true) ((4,1),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a585902885030 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902885030) ((4,0),true) ((4,2),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u689889647210 a585902885030 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a551542620290 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620290 a551542620802 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551542620802) ((4,0),true) ((4,1),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u551911850602 a551542620802 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a551542622338 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551542622338) ((4,0),true) ((4,1),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u551912243818 a551542622338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a551542628482 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551542628482) ((4,0),true) ((4,1),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u551912243818 a551542628482 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a551542620290 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620290 a551542751362 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551542751362) ((4,0),true) ((4,1),true) (good_php_transport p5_30214 p4_0123 RUPResearch.KernelBase.u551911850602 a551542751362 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a551543144578 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551543144578) ((4,0),true) ((4,1),true) (good_php_transport p5_30214 p4_0123 RUPResearch.KernelBase.u551912243818 a551543144578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a551544717442 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551544717442) ((4,0),true) ((4,1),true) (good_php_transport p5_30214 p4_0213 RUPResearch.KernelBase.u551912243818 a551544717442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a551542620290 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620290 a551542620290 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620290 a551542620290 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620290 a551542620290 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551542620290 a551542620290 ((3,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620290 a560132554882 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132554882) ((4,1),true) ((4,2),true) (good_php_transport p5_30412 p4_0123 RUPResearch.KernelBase.u551911850602 a560132554882 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a585902358658 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902358658) ((4,0),true) ((4,2),true) (good_php_transport p5_30412 p4_0123 RUPResearch.KernelBase.u551912243818 a585902358658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a688981573762 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688981573762) ((4,0),true) ((4,1),true) (good_php_transport p5_30412 p4_0213 RUPResearch.KernelBase.u551912243818 a688981573762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551542620290 a551542620290 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a138011484314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011484826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011486362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011517082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011615386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138012008602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019872922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a172371222682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

def a174586341530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r14 : RobS (insert first (PHP 5 4)) 1 (↑a138011484314 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a138011484314 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138011484314 a138011484826 (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011484826) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551911850602 a138011484826 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a138011484314 a138011484314 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138011484826 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011484826) ((3,3),false) ((4,0),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551911850602 a138011484826 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011486362 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011486362) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_0132 RUPResearch.KernelBase.u551912243818 a138011486362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138011517082 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011517082) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u551912243818 a138011517082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011615386 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011615386) ((3,3),false) ((4,0),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u551911850602 a138011615386 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138012008602 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138012008602) ((3,3),false) ((4,0),true) (good_php_transport p5_03214 p4_0132 RUPResearch.KernelBase.u551912243818 a138012008602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138019872922 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019872922) ((3,3),false) ((4,0),true) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u551912243818 a138019872922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a688983679130 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((4,0),true) ((4,1),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a174586341530 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((3,3),false) ((3,3),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a146601418906 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601418906) ((3,3),false) ((4,1),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u551911850602 a146601418906 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a172371222682 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172371222682) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u551912243818 a172371222682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a687767298202 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687767298202) ((3,3),false) ((4,0),true) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u551912243818 a687767298202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a137977962650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978093722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978486938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137986351258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a138112180378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a140125446298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a146601585050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a172337701018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r15 : RobS (insert first (PHP 5 4)) 1 (↑a137977962650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137977962650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977962650 a172472444570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977962650 a137977962650 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a172472444570 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a146601585050 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((3,3),false) ((4,1),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137978093722 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978093722) ((3,3),false) ((4,0),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u551912243818 a137978093722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137978486938 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978486938) ((3,3),false) ((4,0),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u551912243818 a137978486938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137986351258 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986351258) ((3,3),false) ((4,0),true) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u551911850602 a137986351258 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a138011517082 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011517082) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u551912243818 a138011517082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a138112180378 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112180378) ((3,3),false) ((4,0),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u551912243818 a138112180378 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a140125446298 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125446298) ((3,3),false) ((3,3),false) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u551911850602 a140125446298 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a146567897242 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567897242) ((3,3),false) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u551912243818 a146567897242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a172337701018 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337701018) ((3,3),false) ((4,0),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u551912243818 a172337701018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a687733776538 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733776538) ((3,3),false) ((4,0),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u551911850602 a687733776538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

#print axioms r15

end RUPResearch.KernelDominance4
