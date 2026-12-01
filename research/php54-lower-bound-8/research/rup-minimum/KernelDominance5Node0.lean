import KernelDominance5Data

namespace RUPResearch.KernelDominance5

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a172469780480 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469782528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469788672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469813248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469911552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172470304768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172471877632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172478169088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a458110435970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a727636411010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r0 : RobS (insert first (PHP 5 4)) 1 (↑a172469780480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a172469780480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a172469780480 a172469780482 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780482) ((3,3),true) ((4,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u2099722 a172469780482 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a172469780480 a172469780482 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780482) ((3,3),true) ((4,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u2099722 a172469780482 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780488 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780488) ((3,3),true) ((4,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u133642 a172469780488 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780512 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780512) ((3,3),true) ((4,3),true) (good_php_transport p5_34012 p4_2103 RUPResearch.KernelBase.u133642 a172469780512 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780608 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780608) ((3,3),true) ((4,3),true) (good_php_transport p5_34012 p4_1230 RUPResearch.KernelBase.u2099722 a172469780608 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780992) ((3,3),true) ((4,3),true) (good_php_transport p5_34102 p4_1203 RUPResearch.KernelBase.u2099722 a172469780992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469782528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469782528) ((3,3),true) ((4,3),true) (good_php_transport p5_34102 p4_1203 RUPResearch.KernelBase.u133642 a172469782528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469788672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469788672) ((3,3),true) ((4,3),true) (good_php_transport p5_34102 p4_2103 RUPResearch.KernelBase.u133642 a172469788672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469813248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469813248) ((3,3),true) ((4,3),true) (good_php_transport p5_34102 p4_1230 RUPResearch.KernelBase.u2099722 a172469813248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469911552 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469911552) ((3,3),true) ((4,3),true) (good_php_transport p5_34201 p4_1203 RUPResearch.KernelBase.u2099722 a172469911552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172470304768 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172470304768) ((3,3),true) ((4,3),true) (good_php_transport p5_34201 p4_1203 RUPResearch.KernelBase.u133642 a172470304768 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172471877632 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172471877632) ((3,3),true) ((4,3),true) (good_php_transport p5_34201 p4_2103 RUPResearch.KernelBase.u133642 a172471877632 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172478169088 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172478169088) ((3,3),true) ((4,3),true) (good_php_transport p5_34201 p4_1230 RUPResearch.KernelBase.u2099722 a172478169088 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a727636411010 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727636411010) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u689889647210 a727636411010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780480 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172469780480 a172469780480 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172469780480 a458110435970 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458110435970) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u689889647210 a458110435970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a458110435970 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458110435970) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u689889647210 a458110435970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780480 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172469780480 a172469780480 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172469780480 a727636411010 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727636411010) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u689889647210 a727636411010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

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

theorem r1 : RobS (insert first (PHP 5 4)) 1 (↑a43117445120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a43117445120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a43117445120 a43117445122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445122) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u133642 a43117445122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a43117445120 a43117445122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445122) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u133642 a43117445122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445128 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445128) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_1023 RUPResearch.KernelBase.u133642 a43117445128 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445152 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445152) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u2099722 a43117445152 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445248) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_0132 RUPResearch.KernelBase.u2099722 a43117445248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445632) ((3,2),true) ((3,3),true) (good_php_transport p5_34102 p4_0123 RUPResearch.KernelBase.u133642 a43117445632 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117447168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117447168) ((3,2),true) ((3,3),true) (good_php_transport p5_34102 p4_1023 RUPResearch.KernelBase.u133642 a43117447168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117453312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117453312) ((3,2),true) ((3,3),true) (good_php_transport p5_34102 p4_0123 RUPResearch.KernelBase.u2099722 a43117453312 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117477888 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117477888) ((3,2),true) ((3,3),true) (good_php_transport p5_34102 p4_0132 RUPResearch.KernelBase.u2099722 a43117477888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117576192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117576192) ((3,2),true) ((3,3),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u133642 a43117576192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117969408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117969408) ((3,2),true) ((3,3),true) (good_php_transport p5_34201 p4_1023 RUPResearch.KernelBase.u133642 a43117969408 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43119542272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43119542272) ((3,2),true) ((3,3),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u2099722 a43119542272 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43125833728 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43125833728) ((3,2),true) ((3,3),true) (good_php_transport p5_34201 p4_0132 RUPResearch.KernelBase.u2099722 a43125833728 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a663213875360 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663213875360) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u689889647210 a663213875360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a457860751520 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((3,2),true) ((3,2),true) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a457860751520 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((3,2),true) ((3,2),true) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a663213875360 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663213875360) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u689889647210 a663213875360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a671088680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false)}

def a671089192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((3,1),false),((3,2),false)}

def a671090728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,1),false),((3,2),false)}

def a671096872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,1),false),((3,2),false)}

def a671121448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,1),false),((3,2),false)}

def a671219752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,1),false),((3,2),false)}

def a671612968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,1),false),((3,2),false)}

def a673185832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,1),false),((3,2),false)}

def a679477288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261023272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false),((4,0),false)}

def a35030827048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a138110042152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a550426902568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false),((4,3),false)}

def a560132686505 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a561189651050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r2 : RobS (insert first (PHP 5 4)) 1 (↑a671088680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a671088680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088680 a561189651050 (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088680 a561189651050 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671088680 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a671088680 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a560132686505 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671089192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671089192) ((3,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u2099722 a671089192 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671090728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671090728) ((3,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u133642 a671090728 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671096872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671096872) ((3,3),true) ((4,1),true) (good_php_transport p5_03124 p4_2103 RUPResearch.KernelBase.u133642 a671096872 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671121448 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671121448) ((3,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1230 RUPResearch.KernelBase.u2099722 a671121448 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671219752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671219752) ((3,3),true) ((4,1),true) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u2099722 a671219752 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671612968 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671612968) ((3,3),true) ((4,1),true) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u133642 a671612968 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a673185832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673185832) ((3,3),true) ((4,1),true) (good_php_transport p5_03214 p4_2103 RUPResearch.KernelBase.u133642 a673185832 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a679477288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a679477288) ((3,3),true) ((4,1),true) (good_php_transport p5_03214 p4_1230 RUPResearch.KernelBase.u2099722 a679477288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a560132686505 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671088680 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a671088680 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a561189651050 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a9261023272 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261023272) ((3,3),true) ((4,1),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u2099722 a9261023272 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a35030827048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35030827048) ((3,3),true) ((4,2),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u133642 a35030827048 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a138110042152 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110042152) ((3,3),true) ((4,1),true) (good_php_transport p5_03412 p4_2103 RUPResearch.KernelBase.u133642 a138110042152 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a550426902568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426902568) ((3,3),true) ((4,1),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u2099722 a550426902568 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772170 a689788985450 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a689788985450 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167772682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167772682) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u133642 a167772682 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167774218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167774218) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_1023 RUPResearch.KernelBase.u133642 a167774218 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167780362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167780362) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2099722 a167780362 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167804938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167804938) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_0132 RUPResearch.KernelBase.u2099722 a167804938 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167903242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167903242) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u133642 a167903242 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a168296458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168296458) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_1023 RUPResearch.KernelBase.u133642 a168296458 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a169869322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a169869322) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2099722 a169869322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a176160778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176160778) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_0132 RUPResearch.KernelBase.u2099722 a176160778 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a689788985450 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a8757706762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757706762) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u133642 a8757706762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a34527510538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34527510538) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u133642 a34527510538 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a137606725642 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606725642) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2099722 a137606725642 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a549923586058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923586058) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u2099722 a549923586058 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a549789376520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789377032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789378568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789409288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false),((4,3),false)}

def a549789507592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false),((4,3),false)}

def a549789900808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549791473672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549797765128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a549923594248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550326247432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a551936860168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a558379311112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a584149114888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false),((4,3),false)}

def a687228329992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r4 : RobS (insert first (PHP 5 4)) 1 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789376520 a549789376522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((3,1),true) ((3,2),true) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789376520 a549789376522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((3,1),true) ((3,2),true) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789376552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376552) ((3,1),true) ((3,2),true) (good_php_transport p5_01342 p4_2103 RUPResearch.KernelBase.u2149581322 a549789376552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376648) ((3,1),true) ((3,2),true) (good_php_transport p5_04312 p4_3102 RUPResearch.KernelBase.u2149581322 a549789376648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789377032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789377032) ((3,1),true) ((3,2),true) (good_php_transport p5_13042 p4_0213 RUPResearch.KernelBase.u2149581322 a549789377032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789378568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789378568) ((3,1),true) ((3,2),true) (good_php_transport p5_10342 p4_1203 RUPResearch.KernelBase.u2149581322 a549789378568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789409288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789409288) ((3,1),true) ((3,2),true) (good_php_transport p5_14302 p4_3201 RUPResearch.KernelBase.u2149581322 a549789409288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789507592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789507592) ((3,1),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u550293209602 a549789507592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789900808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900808) ((3,1),true) ((3,2),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u550293209602 a549789900808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549791473672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791473672) ((3,1),true) ((3,2),true) (good_php_transport p5_12304 p4_2013 RUPResearch.KernelBase.u550293209602 a549791473672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549797765128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,1),true) ((3,2),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549923594248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923594248) ((3,2),true) ((3,3),true) (good_php_transport p5_30142 p4_1023 RUPResearch.KernelBase.u2149581322 a549923594248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a550326247432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326247432) ((3,1),true) ((3,3),true) (good_php_transport p5_31042 p4_2013 RUPResearch.KernelBase.u2149581322 a550326247432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a551936860168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551936860168) ((3,1),true) ((3,2),true) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u2149581322 a551936860168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a558379311112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379311112) ((3,1),true) ((3,2),true) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u2149581322 a558379311112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a584149114888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149114888) ((3,1),true) ((3,2),true) (good_php_transport p5_40312 p4_1302 RUPResearch.KernelBase.u2149581322 a584149114888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a687228329992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228329992) ((3,1),true) ((3,2),true) (good_php_transport p5_41302 p4_2301 RUPResearch.KernelBase.u2149581322 a687228329992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r5 : RobS (insert first (PHP 5 4)) 1 (↑a550292686850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a550292686850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292686850 a550292686858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686858) ((3,1),true) ((3,3),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u2149581322 a550292686858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a550292686858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686858) ((3,1),true) ((3,3),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u2149581322 a550292686858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686882) ((3,1),true) ((3,3),true) (good_php_transport p5_03142 p4_2013 RUPResearch.KernelBase.u2149581322 a550292686882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686978) ((3,1),true) ((3,3),true) (good_php_transport p5_04132 p4_3012 RUPResearch.KernelBase.u2149581322 a550292686978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292687362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292687362) ((3,1),true) ((3,3),true) (good_php_transport p5_10342 p4_0123 RUPResearch.KernelBase.u2149581322 a550292687362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a550292695042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292695042) ((3,1),true) ((3,3),true) (good_php_transport p5_13042 p4_2103 RUPResearch.KernelBase.u2149581322 a550292695042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292719618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292719618) ((3,1),true) ((3,3),true) (good_php_transport p5_14032 p4_3102 RUPResearch.KernelBase.u2149581322 a550292719618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292817922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292817922) ((3,1),true) ((3,3),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u550293209602 a550292817922 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550293211138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293211138) ((3,1),true) ((3,3),true) (good_php_transport p5_12034 p4_1023 RUPResearch.KernelBase.u550293209602 a550293211138 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550294784002 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294784002) ((3,1),true) ((3,3),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u550293209602 a550294784002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550301075458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301075458) ((3,1),true) ((3,3),true) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u550293209602 a550301075458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550326241282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326241282) ((3,1),true) ((3,3),true) (good_php_transport p5_30142 p4_0213 RUPResearch.KernelBase.u2149581322 a550326241282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550426904578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426904578) ((3,3),true) ((4,1),true) (good_php_transport p5_31042 p4_1203 RUPResearch.KernelBase.u2149581322 a550426904578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a552440170498 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440170498) ((3,1),true) ((4,1),true) (good_php_transport p5_34012 p4_3201 RUPResearch.KernelBase.u2149581322 a552440170498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a558882621442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882621442) ((3,1),true) ((3,3),true) (good_php_transport p5_40132 p4_0312 RUPResearch.KernelBase.u2149581322 a558882621442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a584652425218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652425218) ((3,1),true) ((3,3),true) (good_php_transport p5_41032 p4_1302 RUPResearch.KernelBase.u2149581322 a584652425218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a687731640322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687731640322) ((3,1),true) ((3,3),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u2149581322 a687731640322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a10280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false)}

def a141352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false)}

def a534568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false)}

def a2107432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,2),false)}

def a8398888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,3),false)}

def a33564712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((3,0),false)}

def a134228008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((3,1),false)}

def a536881192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((3,2),false)}

def a2147493928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((3,3),false)}

def a8589944872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((4,0),false)}

def a34359748648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((4,1),false)}

def a137438963752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((4,2),false)}

def a549755824168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((4,3),false)}

def a560535333545 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560535349610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r6 : RobS (insert first (PHP 5 4)) 1 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10280 a560535349610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10280 a560535349610 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535333545 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,1),true) ((3,2),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a560535333545 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,1),true) ((3,2),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535349610 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a141352 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a141352) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u2099722 a141352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a534568 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a534568) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u133642 a534568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2107432 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2107432) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u133642 a2107432 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8398888 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8398888) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u2099722 a8398888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a33564712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33564712) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u2099722 a33564712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a134228008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134228008) ((3,2),true) ((3,3),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u133642 a134228008 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a536881192 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536881192) ((3,1),true) ((3,3),true) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u133642 a536881192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2147493928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147493928) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u2099722 a2147493928 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8589944872 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589944872) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u2099722 a8589944872 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a34359748648 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359748648) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u133642 a34359748648 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a137438963752 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438963752) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_2103 RUPResearch.KernelBase.u133642 a137438963752 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a549755824168 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755824168) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u2099722 a549755824168 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r7 : RobS (insert first (PHP 5 4)) 1 (↑a2570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2570 a689889647210 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,1),true) ((4,1),true) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2570 a2570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a2570 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a689889647210 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,1),true) ((4,1),true) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a689889634970 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((3,1),true) ((4,1),true) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2570 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a2570 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a689889634970 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((3,1),true) ((4,1),true) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a689889647210 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,1),true) ((4,1),true) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a133642 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a133642) ((3,1),true) ((3,2),true) RUPResearch.KernelBase.good133642 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a526858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a526858) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u133642 a526858 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2099722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2099722) ((3,1),true) ((3,2),true) RUPResearch.KernelBase.good2099722 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a8391178 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8391178) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u2099722 a8391178 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a33557002 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33557002) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u133642 a33557002 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a134220298 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134220298) ((3,2),true) ((3,3),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u133642 a134220298 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a536873482 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536873482) ((3,1),true) ((3,3),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u2099722 a536873482 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2147486218 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147486218) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u2099722 a2147486218 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a8589937162 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589937162) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u133642 a8589937162 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a34359740938 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359740938) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u133642 a34359740938 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a137438956042 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438956042) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u2099722 a137438956042 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a549755816458 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755816458) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u2099722 a549755816458 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a45785154050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785154058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785154082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785154178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785156098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785162242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785186818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785678338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45787251202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793542658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a664262550050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r8 : RobS (insert first (PHP 5 4)) 1 (↑a45785154050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a45785154050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a45785154050 a45785154058 (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154058) ((4,2),true) ((4,3),true) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551911850602 a45785154058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154058 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154058) ((4,2),true) ((4,3),true) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551911850602 a45785154058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785154082 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154082) ((4,2),true) ((4,3),true) (good_php_transport p5_34012 p4_1230 RUPResearch.KernelBase.u551912243818 a45785154082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785154178 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154178) ((4,2),true) ((4,3),true) (good_php_transport p5_34012 p4_1320 RUPResearch.KernelBase.u551912243818 a45785154178 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785156098 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785156098) ((4,2),true) ((4,3),true) (good_php_transport p5_31402 p4_1230 RUPResearch.KernelBase.u551911850602 a45785156098 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785162242 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785162242) ((4,2),true) ((4,3),true) (good_php_transport p5_34102 p4_1230 RUPResearch.KernelBase.u551912243818 a45785162242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785186818 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785186818) ((4,2),true) ((4,3),true) (good_php_transport p5_34102 p4_1320 RUPResearch.KernelBase.u551912243818 a45785186818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785678338 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785678338) ((4,2),true) ((4,3),true) (good_php_transport p5_32401 p4_1230 RUPResearch.KernelBase.u551911850602 a45785678338 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45787251202 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45787251202) ((4,2),true) ((4,3),true) (good_php_transport p5_34201 p4_1230 RUPResearch.KernelBase.u551912243818 a45787251202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45793542658 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542658) ((4,2),true) ((4,3),true) (good_php_transport p5_34201 p4_1320 RUPResearch.KernelBase.u551912243818 a45793542658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a45785154050 a45785154050 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a458110435970 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458110435970) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u689889647210 a458110435970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a664262550050 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664262550050) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_1302 RUPResearch.KernelBase.u689889647210 a664262550050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a11425415690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425423882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425939978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433804298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a148864369162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148866474650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a561181229578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r9 : RobS (insert first (PHP 5 4)) 1 (↑a11425415690 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11425415690 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415690 a561189651050 (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a561189651050 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a148866474650 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((4,1),true) ((4,3),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425417738 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425417738) ((4,1),true) ((4,2),true) (good_php_transport p5_30124 p4_1230 RUPResearch.KernelBase.u551911850602 a11425417738 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425423882 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425423882) ((4,1),true) ((4,2),true) (good_php_transport p5_30124 p4_1230 RUPResearch.KernelBase.u551912243818 a11425423882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425448458 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425448458) ((4,1),true) ((4,2),true) (good_php_transport p5_30124 p4_1320 RUPResearch.KernelBase.u551912243818 a11425448458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425939978 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425939978) ((4,1),true) ((4,2),true) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551911850602 a11425939978 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11427512842 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512842) ((4,1),true) ((4,2),true) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551912243818 a11427512842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11433804298 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433804298) ((4,1),true) ((4,2),true) (good_php_transport p5_30214 p4_1320 RUPResearch.KernelBase.u551912243818 a11433804298 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11425415690 a11425415690 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a45785154058 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154058) ((4,2),true) ((4,3),true) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551911850602 a45785154058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a148864369162 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369162) ((4,1),true) ((4,3),true) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551912243818 a148864369162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a561181229578 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229578) ((4,1),true) ((4,2),true) (good_php_transport p5_30412 p4_1320 RUPResearch.KernelBase.u551912243818 a561181229578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a552045936746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045937258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045938794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045944938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046067818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046461034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552048033898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a560635871338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a586405675114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689484890218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r10 : RobS (insert first (PHP 5 4)) 1 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := by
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

def a560535208042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a586305011818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586909517930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a689384226922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r11 : RobS (insert first (PHP 5 4)) 1 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551945273450 a551945273962 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551945273450 a551945273450 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273962 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945275498 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((3,1),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945281642 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945281642) ((3,1),true) ((3,2),true) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u551912243818 a551945281642 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945404522 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945404522) ((3,1),true) ((3,2),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551911850602 a551945404522 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945797738 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945797738) ((3,1),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u551912243818 a551945797738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551947370602 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551947370602) ((3,1),true) ((3,2),true) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u551912243818 a551947370602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a689788985450 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586909517930 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586909517930) ((3,1),true) ((3,1),true) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u689889647210 a586909517930 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a560535208042 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535208042) ((3,1),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551911850602 a560535208042 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586305011818 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586305011818) ((3,1),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551912243818 a586305011818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a689384226922 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689384226922) ((3,1),true) ((3,2),true) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u551912243818 a689384226922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8757838505 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757840553 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757846697 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757871273 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8758362793 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8759935657 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8766227113 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a43117576873 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a146196791977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148614816425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a558513652393 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

theorem r12 : RobS (insert first (PHP 5 4)) 1 (↑a8757838505 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8757838505 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8757838505 a8757840553 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((3,2),true) ((3,3),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8757838505 a8757838505 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757840553 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((3,2),true) ((3,3),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757846697 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757846697) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_1230 RUPResearch.KernelBase.u551912243818 a8757846697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757871273 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757871273) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u551912243818 a8757871273 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8758362793 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362793) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u551911850602 a8758362793 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8759935657 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8759935657) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_1230 RUPResearch.KernelBase.u551912243818 a8759935657 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8766227113 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8766227113) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_1320 RUPResearch.KernelBase.u551912243818 a8766227113 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a560132686505 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a148614816425 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a43117576873 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117576873) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551911850602 a43117576873 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a146196791977 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146196791977) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551912243818 a146196791977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a558513652393 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558513652393) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u551912243818 a558513652393 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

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

def a8631885832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a34401689608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a137480904712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,2),false)}

theorem r13 : RobS (insert first (PHP 5 4)) 1 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41951240 a41951242 (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,1),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41951240 a41951242 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,1),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951272 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951272) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u2149581322 a41951272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951368 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951368) ((3,1),true) ((3,2),true) (good_php_transport p5_02314 p4_3102 RUPResearch.KernelBase.u2149581322 a41951368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951752 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951752) ((3,1),true) ((3,2),true) (good_php_transport p5_13024 p4_0213 RUPResearch.KernelBase.u2149581322 a41951752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41953288 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41953288) ((3,1),true) ((3,2),true) (good_php_transport p5_10324 p4_1203 RUPResearch.KernelBase.u2149581322 a41953288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41984008 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41984008) ((3,1),true) ((3,2),true) (good_php_transport p5_12304 p4_3201 RUPResearch.KernelBase.u2149581322 a41984008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42082312 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42082312) ((3,1),true) ((3,2),true) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u2149581322 a42082312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42475528 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42475528) ((3,1),true) ((3,2),true) (good_php_transport p5_20314 p4_1302 RUPResearch.KernelBase.u2149581322 a42475528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a44048392 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44048392) ((3,1),true) ((3,2),true) (good_php_transport p5_21304 p4_2301 RUPResearch.KernelBase.u2149581322 a44048392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951240 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a176168968 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176168968) ((3,2),true) ((3,3),true) (good_php_transport p5_30124 p4_1023 RUPResearch.KernelBase.u2149581322 a176168968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a578822152 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578822152) ((3,1),true) ((3,3),true) (good_php_transport p5_31024 p4_2013 RUPResearch.KernelBase.u2149581322 a578822152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a2189434888 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189434888) ((3,1),true) ((3,2),true) (good_php_transport p5_32014 p4_3012 RUPResearch.KernelBase.u2149581322 a2189434888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a8631885832 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8631885832) ((3,1),true) ((3,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u550293209602 a8631885832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a34401689608 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401689608) ((3,1),true) ((3,2),true) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u550293209602 a34401689608 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a137480904712 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480904712) ((3,1),true) ((3,2),true) (good_php_transport p5_14302 p4_2013 RUPResearch.KernelBase.u550293209602 a137480904712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a549797765128 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,1),true) ((3,2),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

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

def a551905396738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,3),false)}

theorem r14 : RobS (insert first (PHP 5 4)) 1 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149582850 a2149582858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582858) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149582858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582858) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582882) ((3,1),true) ((3,2),true) (good_php_transport p5_02134 p4_2013 RUPResearch.KernelBase.u2149581322 a2149582882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582978) ((3,1),true) ((3,2),true) (good_php_transport p5_03124 p4_3012 RUPResearch.KernelBase.u2149581322 a2149582978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149583362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149583362) ((3,1),true) ((3,2),true) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u2149581322 a2149583362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149591042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149591042) ((3,1),true) ((3,2),true) (good_php_transport p5_12034 p4_2103 RUPResearch.KernelBase.u2149581322 a2149591042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149615618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149615618) ((3,1),true) ((3,2),true) (good_php_transport p5_13024 p4_3102 RUPResearch.KernelBase.u2149581322 a2149615618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149713922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149713922) ((3,1),true) ((3,2),true) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u2149581322 a2149713922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2150107138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2150107138) ((3,1),true) ((3,2),true) (good_php_transport p5_21034 p4_1203 RUPResearch.KernelBase.u2149581322 a2150107138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2157971458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2157971458) ((3,1),true) ((3,2),true) (good_php_transport p5_23014 p4_3201 RUPResearch.KernelBase.u2149581322 a2157971458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2183137282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183137282) ((3,1),true) ((3,2),true) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u2149581322 a2183137282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2283800578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2283800578) ((3,2),true) ((4,1),true) (good_php_transport p5_31024 p4_1302 RUPResearch.KernelBase.u2149581322 a2283800578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2686453762 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2686453762) ((3,1),true) ((4,1),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u2149581322 a2686453762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a10739517442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739517442) ((3,1),true) ((3,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u550293209602 a10739517442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a36509321218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509321218) ((3,1),true) ((3,2),true) (good_php_transport p5_14023 p4_1023 RUPResearch.KernelBase.u550293209602 a36509321218 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a139588536322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588536322) ((3,1),true) ((3,2),true) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u550293209602 a139588536322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a551905396738 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551905396738) ((3,1),true) ((3,2),true) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a551911721066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911852138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912245354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913818218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a552448591978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a560501655658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a586271459434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a689350674538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r15 : RobS (insert first (PHP 5 4)) 1 (↑a551911721066 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911721066 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911721066 a689889647210 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,1),true) ((4,1),true) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911721066 a551911721066 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a689889647210 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,1),true) ((4,1),true) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a560535349610 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911852138 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911852138) ((3,1),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u551912243818 a551911852138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551912245354 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912245354) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u551911850602 a551912245354 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551913818218 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913818218) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u551912243818 a551913818218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551945275498 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((3,1),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a552045938794 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045938794) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u551911850602 a552045938794 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a552448591978 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448591978) ((3,1),true) ((4,1),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u551912243818 a552448591978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a560501655658 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501655658) ((3,1),true) ((3,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a586271459434 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271459434) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u551911850602 a586271459434 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a689350674538 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350674538) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u551912243818 a689350674538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r15

end RUPResearch.KernelDominance5
