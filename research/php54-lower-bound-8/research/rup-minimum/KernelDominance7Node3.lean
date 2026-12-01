import KernelDominance7Node2

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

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

def a137606758402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138110074882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720687618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a146163138562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a171932942338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a687329017858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r48 : RobS (insert first (PHP 5 4)) 1 (↑a137573203970 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137573203970 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573203970 a137573203978 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573203978) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u2149581322 a137573203978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a137573203978 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573203978) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u2149581322 a137573203978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204002 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204002) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2013 RUPResearch.KernelBase.u2149581322 a137573204002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204098 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204098) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_3012 RUPResearch.KernelBase.u2149581322 a137573204098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204482 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204482) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_0312 RUPResearch.KernelBase.u2149581322 a137573204482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573206018 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573206018) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_1302 RUPResearch.KernelBase.u2149581322 a137573206018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573212162 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573212162) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_2301 RUPResearch.KernelBase.u2149581322 a137573212162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a137573335042 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335042) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0123 RUPResearch.KernelBase.u550293209602 a137573335042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573728258 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573728258) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u550293209602 a137573728258 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137575301122 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137575301122) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u550293209602 a137575301122 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137581592578 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581592578) ((3,2),true) ((3,3),true) (good_php_transport p5_12034 p4_3012 RUPResearch.KernelBase.u550293209602 a137581592578 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137606758402 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606758402) ((2,3),true) ((3,2),true) (good_php_transport p5_30412 p4_0123 RUPResearch.KernelBase.u2149581322 a137606758402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a138110074882 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110074882) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_2103 RUPResearch.KernelBase.u2149581322 a138110074882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a139720687618 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720687618) ((2,3),true) ((3,2),true) (good_php_transport p5_31042 p4_3102 RUPResearch.KernelBase.u2149581322 a139720687618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a146163138562 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163138562) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_0213 RUPResearch.KernelBase.u2149581322 a146163138562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a171932942338 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171932942338) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u2149581322 a171932942338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a687329017858 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687329017858) ((2,3),true) ((3,2),true) (good_php_transport p5_41032 p4_3201 RUPResearch.KernelBase.u2149581322 a687329017858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a41120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false)}

def a172192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false)}

def a565408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,1),false)}

def a2138272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false)}

def a8429728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,3),false)}

def a33595552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((3,0),false)}

def a134258848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((3,1),false)}

def a536912032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((3,2),false)}

def a2147524768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((3,3),false)}

def a8589975712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((4,0),false)}

def a34359779488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((4,1),false)}

def a43118143145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43118143910 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a137438994592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((4,2),false)}

def a549755855008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((4,3),false)}

theorem r49 : RobS (insert first (PHP 5 4)) 1 (↑a41120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a41120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41120 a43118143910 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143910) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143910 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41120 a43118143910 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143910) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143910 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a43118143145 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a41120 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41120 a41120 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41120 a43118143145 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a43118143910 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143910) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143910 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a41120 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41120 a41120 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41120 a172192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172192) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u2099722 a172192 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a565408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a565408) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2310 RUPResearch.KernelBase.u2099722 a565408 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a2138272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2138272) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u133642 a2138272 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a8429728 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8429728) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3201 RUPResearch.KernelBase.u133642 a8429728 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a33595552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33595552) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2301 RUPResearch.KernelBase.u2099722 a33595552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a134258848 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134258848) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2310 RUPResearch.KernelBase.u2099722 a134258848 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a536912032 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536912032) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2301 RUPResearch.KernelBase.u133642 a536912032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a2147524768 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147524768) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3201 RUPResearch.KernelBase.u133642 a2147524768 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a8589975712 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589975712) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2301 RUPResearch.KernelBase.u2099722 a8589975712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a34359779488 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359779488) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_2310 RUPResearch.KernelBase.u2099722 a34359779488 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a137438994592 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438994592) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2301 RUPResearch.KernelBase.u133642 a137438994592 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a549755855008 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755855008) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3201 RUPResearch.KernelBase.u133642 a549755855008 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a34952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false)}

def a166024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false)}

def a559240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false)}

def a2132104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,2),false)}

def a8423560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,3),false)}

def a33589384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((3,0),false)}

def a134252680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((3,1),false)}

def a536905864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((3,2),false)}

def a2147518600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((3,3),false)}

def a8589969544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((4,0),false)}

def a34359773320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((4,1),false)}

def a137438988424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((4,2),false)}

def a146601581225 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146601585050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a549755848840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((4,3),false)}

theorem r50 : RobS (insert first (PHP 5 4)) 1 (↑a34952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34952 a146601585050 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34952 a146601585050 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601581225 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601581225 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601585050 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a166024 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a166024) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u2099722 a166024 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a559240 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a559240) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u133642 a559240 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a2132104 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2132104) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u2099722 a2132104 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a8423560 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8423560) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3102 RUPResearch.KernelBase.u133642 a8423560 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a33589384 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33589384) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u2099722 a33589384 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a134252680 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134252680) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u133642 a134252680 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a536905864 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536905864) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u2099722 a536905864 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a2147518600 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147518600) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3102 RUPResearch.KernelBase.u133642 a2147518600 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a8589969544 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589969544) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u2099722 a8589969544 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34359773320 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359773320) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u133642 a34359773320 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a137438988424 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438988424) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u2099722 a137438988424 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a549755848840 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755848840) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3102 RUPResearch.KernelBase.u133642 a549755848840 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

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

theorem r51 : RobS (insert first (PHP 5 4)) 1 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10280 a560535349610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10280 a560535349610 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535333545 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a560535333545 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535349610 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a141352 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a141352) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u2099722 a141352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a534568 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a534568) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u133642 a534568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2107432 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2107432) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u133642 a2107432 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8398888 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8398888) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u2099722 a8398888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a33564712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33564712) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u2099722 a33564712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a134228008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134228008) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u133642 a134228008 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a536881192 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536881192) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u133642 a536881192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2147493928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147493928) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u2099722 a2147493928 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8589944872 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589944872) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u2099722 a8589944872 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a34359748648 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359748648) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u133642 a34359748648 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a137438963752 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438963752) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2103 RUPResearch.KernelBase.u133642 a137438963752 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a549755824168 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755824168) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u2099722 a549755824168 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r52 : RobS (insert first (PHP 5 4)) 1 (↑a33410 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a33410 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33410 a172472444570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33410 a33410 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a172472444570 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a172472441510 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33410 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a33410 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a172472441510 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a172472444570 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33410 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a164482 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a164482) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u133642 a164482 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a557698 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a557698) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u2099722 a557698 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a2130562 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2130562) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0321 RUPResearch.KernelBase.u2099722 a2130562 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a8422018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8422018) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u133642 a8422018 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33587842 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33587842) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u133642 a33587842 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a134251138 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134251138) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u2099722 a134251138 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a536904322 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536904322) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0321 RUPResearch.KernelBase.u2099722 a536904322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a2147517058 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147517058) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u133642 a2147517058 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a8589968002 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589968002) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u133642 a8589968002 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a34359771778 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359771778) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u2099722 a34359771778 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a137438986882 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438986882) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0321 RUPResearch.KernelBase.u2099722 a137438986882 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a549755847298 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755847298) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u133642 a549755847298 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a8738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false)}

def a139810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false)}

def a533026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,1),false)}

def a2105890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,2),false)}

def a8397346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,3),false)}

def a33563170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((3,0),false)}

def a134226466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((3,1),false)}

def a536879650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((3,2),false)}

def a2147492386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((3,3),false)}

def a8589943330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((4,0),false)}

def a34359747106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((4,1),false)}

def a137438962210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((4,2),false)}

def a549755822626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((4,3),false)}

def a586406193830 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586406209130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r53 : RobS (insert first (PHP 5 4)) 1 (↑a8738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8738 a586406209130 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8738 a8738 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8738 a586406209130 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8738 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8738 a586406193830 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406193830) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406193830 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8738 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8738 a586406193830 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406193830) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406193830 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8738 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8738 a586406209130 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a139810 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139810) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u133642 a139810 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a533026 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a533026) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u2099722 a533026 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a2105890 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2105890) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2013 RUPResearch.KernelBase.u133642 a2105890 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8397346 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8397346) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_0231 RUPResearch.KernelBase.u2099722 a8397346 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a33563170 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33563170) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u133642 a33563170 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a134226466 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134226466) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u2099722 a134226466 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a536879650 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536879650) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2013 RUPResearch.KernelBase.u133642 a536879650 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a2147492386 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147492386) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0231 RUPResearch.KernelBase.u2099722 a2147492386 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8589943330 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589943330) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u133642 a8589943330 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a34359747106 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359747106) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u2099722 a34359747106 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a137438962210 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438962210) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2013 RUPResearch.KernelBase.u133642 a137438962210 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a549755822626 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755822626) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0231 RUPResearch.KernelBase.u2099722 a549755822626 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a10737426440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,0),false)}

def a10737426442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,3),false),((4,0),false)}

def a10737426472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,3),false),((4,0),false)}

def a10737426568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,3),false),((4,0),false)}

def a10737426952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,3),false),((4,0),false)}

def a10737428488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,3),false),((4,0),false)}

def a10737459208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,3),false),((4,0),false)}

def a10737557512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,0),false)}

def a10737950728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10745815048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,3),false),((4,0),false)}

def a10770980872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10871644168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a11274297352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((3,3),false),((4,0),false)}

def a45097164808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148176379912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a560493240328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r54 : RobS (insert first (PHP 5 4)) 1 (↑a10737426440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10737426440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737426440 a10737426442 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426442) ((2,3),true) ((3,2),true) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u2149581322 a10737426442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737426440 a10737426442 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426442) ((2,3),true) ((3,2),true) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u2149581322 a10737426442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426440 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737426440 a10737426472 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426472) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_2103 RUPResearch.KernelBase.u2149581322 a10737426472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426568 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426568) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3102 RUPResearch.KernelBase.u2149581322 a10737426568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426952 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426952) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_0213 RUPResearch.KernelBase.u2149581322 a10737426952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737428488 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737428488) ((2,3),true) ((3,2),true) (good_php_transport p5_10432 p4_1203 RUPResearch.KernelBase.u2149581322 a10737428488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426440 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737426440 a10737459208 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737459208) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_3201 RUPResearch.KernelBase.u2149581322 a10737459208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737557512 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737557512) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u550293209602 a10737557512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737950728 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737950728) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u550293209602 a10737950728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10739523592 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739523592) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_2013 RUPResearch.KernelBase.u550293209602 a10739523592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10745815048 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10745815048) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_3012 RUPResearch.KernelBase.u550293209602 a10745815048 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10770980872 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10770980872) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u2149581322 a10770980872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10871644168 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10871644168) ((2,3),true) ((3,2),true) (good_php_transport p5_30412 p4_1302 RUPResearch.KernelBase.u2149581322 a10871644168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a11274297352 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274297352) ((2,3),true) ((4,1),false) (good_php_transport p5_31402 p4_2301 RUPResearch.KernelBase.u2149581322 a11274297352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426440 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737426440 a10737426440 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737426440 a45097164808 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097164808) ((4,1),false) ((4,1),false) (good_php_transport p5_40132 p4_1023 RUPResearch.KernelBase.u2149581322 a45097164808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a148176379912 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176379912) ((2,3),true) ((3,2),true) (good_php_transport p5_41032 p4_2013 RUPResearch.KernelBase.u2149581322 a148176379912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a560493240328 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560493240328) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_3012 RUPResearch.KernelBase.u2149581322 a560493240328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a139586439170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,2),false)}

def a139586439178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,3),false),((4,2),false)}

def a139586439202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,3),false),((4,2),false)}

def a139586439298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,3),false),((4,2),false)}

def a139586439682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,3),false),((4,2),false)}

def a139586447362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,3),false),((4,2),false)}

def a139586471938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,3),false),((4,2),false)}

def a139586570242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139588536322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a139594827778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a139619993602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720656898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a140123310082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176373762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946177538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a689342253058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r55 : RobS (insert first (PHP 5 4)) 1 (↑a139586439170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586439170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586439170 a139586439178 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439178) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_1023 RUPResearch.KernelBase.u2149581322 a139586439178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a139586439178 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439178) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_1023 RUPResearch.KernelBase.u2149581322 a139586439178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439202 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439202) ((2,3),true) ((3,2),true) (good_php_transport p5_04132 p4_2013 RUPResearch.KernelBase.u2149581322 a139586439202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439298 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439298) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_3012 RUPResearch.KernelBase.u2149581322 a139586439298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439682) ((2,3),true) ((3,2),true) (good_php_transport p5_10432 p4_0123 RUPResearch.KernelBase.u2149581322 a139586439682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a139586447362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586447362) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_2103 RUPResearch.KernelBase.u2149581322 a139586447362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586471938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586471938) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_3102 RUPResearch.KernelBase.u2149581322 a139586471938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586570242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586570242) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_0123 RUPResearch.KernelBase.u550293209602 a139586570242 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586963458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586963458) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_1023 RUPResearch.KernelBase.u550293209602 a139586963458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139588536322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588536322) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u550293209602 a139588536322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139594827778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594827778) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u550293209602 a139594827778 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139619993602 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139619993602) ((2,3),true) ((3,2),true) (good_php_transport p5_30142 p4_0312 RUPResearch.KernelBase.u2149581322 a139619993602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139720656898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720656898) ((2,3),true) ((3,2),true) (good_php_transport p5_31042 p4_1302 RUPResearch.KernelBase.u2149581322 a139720656898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a140123310082 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123310082) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u2149581322 a140123310082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a148176373762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176373762) ((2,3),true) ((3,2),true) (good_php_transport p5_40132 p4_0213 RUPResearch.KernelBase.u2149581322 a148176373762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a173946177538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946177538) ((4,1),false) ((4,1),false) (good_php_transport p5_41032 p4_1203 RUPResearch.KernelBase.u2149581322 a173946177538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a689342253058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342253058) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_3201 RUPResearch.KernelBase.u2149581322 a689342253058 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549789376520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789377032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789378568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789409288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false),((4,3),false)}

def a549789507592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false),((4,3),false)}

def a549789900808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549797765128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a549923594248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550326247432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a551936860168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a558379311112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a584149114888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false),((4,3),false)}

def a687228329992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r56 : RobS (insert first (PHP 5 4)) 1 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789376520 a549789376522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789376520 a549789376522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789376552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376552) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_2103 RUPResearch.KernelBase.u2149581322 a549789376552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376648) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3102 RUPResearch.KernelBase.u2149581322 a549789376648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789377032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789377032) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_0213 RUPResearch.KernelBase.u2149581322 a549789377032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789378568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789378568) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_1203 RUPResearch.KernelBase.u2149581322 a549789378568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789409288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789409288) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_3201 RUPResearch.KernelBase.u2149581322 a549789409288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789507592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789507592) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u550293209602 a549789507592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789900808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900808) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u550293209602 a549789900808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549791473672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791473672) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_2013 RUPResearch.KernelBase.u550293209602 a549791473672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549797765128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549923594248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923594248) ((2,3),true) ((3,2),true) (good_php_transport p5_30142 p4_1023 RUPResearch.KernelBase.u2149581322 a549923594248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a550326247432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326247432) ((2,3),true) ((3,3),true) (good_php_transport p5_31042 p4_2013 RUPResearch.KernelBase.u2149581322 a550326247432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a551936860168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551936860168) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u2149581322 a551936860168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a558379311112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379311112) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u2149581322 a558379311112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a584149114888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149114888) ((4,1),false) ((4,1),false) (good_php_transport p5_40312 p4_1302 RUPResearch.KernelBase.u2149581322 a584149114888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a687228329992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228329992) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_2301 RUPResearch.KernelBase.u2149581322 a687228329992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a550292686850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292686858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292686882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292686978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292687362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292695042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,2),false),((4,3),false)}

def a550292719618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false),((4,3),false)}

def a550292817922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550294784002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301075458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326241282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a550426904578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,2),false),((4,3),false)}

def a552440170498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a558882621442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652425218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a687731640322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r57 : RobS (insert first (PHP 5 4)) 1 (↑a550292686850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a550292686850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292686850 a550292686858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686858) ((2,3),true) ((3,3),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u2149581322 a550292686858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a550292686858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686858) ((2,3),true) ((3,3),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u2149581322 a550292686858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686882) ((2,3),true) ((3,3),true) (good_php_transport p5_03142 p4_2013 RUPResearch.KernelBase.u2149581322 a550292686882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686978) ((2,3),true) ((3,3),true) (good_php_transport p5_04132 p4_3012 RUPResearch.KernelBase.u2149581322 a550292686978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292687362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292687362) ((2,3),true) ((3,3),true) (good_php_transport p5_10342 p4_0123 RUPResearch.KernelBase.u2149581322 a550292687362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a550292695042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292695042) ((2,3),true) ((3,3),true) (good_php_transport p5_13042 p4_2103 RUPResearch.KernelBase.u2149581322 a550292695042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292719618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292719618) ((2,3),true) ((3,3),true) (good_php_transport p5_14032 p4_3102 RUPResearch.KernelBase.u2149581322 a550292719618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292817922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292817922) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u550293209602 a550292817922 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550293211138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293211138) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_1023 RUPResearch.KernelBase.u550293209602 a550293211138 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550294784002 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294784002) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u550293209602 a550294784002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550301075458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301075458) ((3,3),true) ((4,1),false) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u550293209602 a550301075458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550326241282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326241282) ((2,3),true) ((3,3),true) (good_php_transport p5_30142 p4_0213 RUPResearch.KernelBase.u2149581322 a550326241282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550426904578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426904578) ((2,3),true) ((3,3),true) (good_php_transport p5_31042 p4_1203 RUPResearch.KernelBase.u2149581322 a550426904578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a552440170498 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440170498) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_3201 RUPResearch.KernelBase.u2149581322 a552440170498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a558882621442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882621442) ((2,3),true) ((3,3),true) (good_php_transport p5_40132 p4_0312 RUPResearch.KernelBase.u2149581322 a558882621442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a584652425218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652425218) ((4,1),false) ((4,1),false) (good_php_transport p5_41032 p4_1302 RUPResearch.KernelBase.u2149581322 a584652425218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a687731640322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687731640322) ((2,3),true) ((3,3),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u2149581322 a687731640322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549890039810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890039818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890039842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890039938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890040322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890041858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890072578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,1),false),((4,3),false)}

def a549890170882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890564098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,1),false),((4,3),false)}

def a549898428418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false),((4,3),false)}

def a549923594242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550426910722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((3,2),false),((4,3),false)}

def a552037523458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a558479974402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,0),false),((4,3),false)}

def a584249778178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,1),false),((4,3),false)}

def a687328993282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r58 : RobS (insert first (PHP 5 4)) 1 (↑a549890039810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549890039810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890039810 a549890039818 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890039818) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_1023 RUPResearch.KernelBase.u2149581322 a549890039818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890039810 a549890039810 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890039810 a549890039818 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890039818) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_1023 RUPResearch.KernelBase.u2149581322 a549890039818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039842 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890039842) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_2013 RUPResearch.KernelBase.u2149581322 a549890039842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039938 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890039938) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3012 RUPResearch.KernelBase.u2149581322 a549890039938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890040322 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890040322) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_0213 RUPResearch.KernelBase.u2149581322 a549890040322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890041858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890041858) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_1203 RUPResearch.KernelBase.u2149581322 a549890041858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039810 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890039810 a549890072578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890072578) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_3201 RUPResearch.KernelBase.u2149581322 a549890072578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890170882 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890170882) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u550293209602 a549890170882 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890564098 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890564098) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u550293209602 a549890564098 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549892136962 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892136962) ((2,3),true) ((3,2),true) (good_php_transport p5_12034 p4_2013 RUPResearch.KernelBase.u550293209602 a549892136962 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549898428418 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549898428418) ((3,2),true) ((3,3),true) (good_php_transport p5_24031 p4_3012 RUPResearch.KernelBase.u550293209602 a549898428418 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549923594242 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923594242) ((2,3),true) ((3,2),true) (good_php_transport p5_30142 p4_0123 RUPResearch.KernelBase.u2149581322 a549923594242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039810 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890039810 a550426910722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426910722) ((2,3),true) ((3,3),true) (good_php_transport p5_31042 p4_2103 RUPResearch.KernelBase.u2149581322 a550426910722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a552037523458 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552037523458) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_3102 RUPResearch.KernelBase.u2149581322 a552037523458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a558479974402 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558479974402) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_0312 RUPResearch.KernelBase.u2149581322 a558479974402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a584249778178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584249778178) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_1302 RUPResearch.KernelBase.u2149581322 a584249778178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a687328993282 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687328993282) ((2,3),true) ((3,2),true) (good_php_transport p5_41032 p4_2301 RUPResearch.KernelBase.u2149581322 a687328993282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039810 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a35684360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false)}

def a35684362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false),((3,0),false)}

def a35684392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,2),false),((3,0),false)}

def a35684488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false),((3,0),false)}

def a35684872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,2),false),((3,0),false)}

def a35686408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,2),false),((3,0),false)}

def a35692552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false)}

def a35815432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false)}

def a36208648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,2),false),((3,0),false)}

def a44072968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false)}

def a169902088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((3,1),false)}

def a572555272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((3,2),false)}

def a2183168008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((3,3),false)}

def a8625618952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,0),false)}

def a34395422728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,1),false)}

theorem r59 : RobS (insert first (PHP 5 4)) 1 (↑a35684360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a35684360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35684360 a35684362 (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684362) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2149581322 a35684362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35684360 a35684362 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684362) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2149581322 a35684362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a35684392 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684392) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_2103 RUPResearch.KernelBase.u2149581322 a35684392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684488 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684488) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3102 RUPResearch.KernelBase.u2149581322 a35684488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684872 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684872) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_0312 RUPResearch.KernelBase.u2149581322 a35684872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35686408 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35686408) ((2,3),true) ((3,2),true) (good_php_transport p5_10324 p4_1302 RUPResearch.KernelBase.u2149581322 a35686408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35692552 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35692552) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_2301 RUPResearch.KernelBase.u2149581322 a35692552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a35815432 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35815432) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u2149581322 a35815432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a36208648 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36208648) ((2,3),true) ((3,2),true) (good_php_transport p5_20314 p4_1203 RUPResearch.KernelBase.u2149581322 a36208648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a44072968 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44072968) ((3,2),true) ((3,3),true) (good_php_transport p5_21304 p4_3201 RUPResearch.KernelBase.u2149581322 a44072968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a169902088 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a169902088) ((2,3),true) ((3,2),true) (good_php_transport p5_30214 p4_1023 RUPResearch.KernelBase.u2149581322 a169902088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a572555272 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572555272) ((2,3),true) ((3,3),true) (good_php_transport p5_32014 p4_2013 RUPResearch.KernelBase.u2149581322 a572555272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a2183168008 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183168008) ((2,3),true) ((3,2),true) (good_php_transport p5_31024 p4_3012 RUPResearch.KernelBase.u2149581322 a2183168008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a8625618952 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625618952) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_0123 RUPResearch.KernelBase.u550293209602 a8625618952 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a34395422728 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395422728) ((4,1),false) ((4,1),false) (good_php_transport p5_04321 p4_1023 RUPResearch.KernelBase.u550293209602 a34395422728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a137474637832 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137474637832) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u550293209602 a137474637832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a549791498248 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791498248) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_3012 RUPResearch.KernelBase.u550293209602 a549791498248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a537034760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a537034762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a537034792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false),((3,2),false)}

def a537034888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((3,2),false)}

def a537035272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,0),false),((3,2),false)}

def a537036808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a537042952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((3,2),false)}

def a537559048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,1),false),((3,2),false)}

def a539131912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((3,2),false)}

def a545423368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,3),false),((3,2),false)}

def a570589192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false)}

def a671252488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,1),false),((3,2),false)}

def a2684518408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((3,3),false)}

def a34896773128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a137975988232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,2),false)}

theorem r60 : RobS (insert first (PHP 5 4)) 1 (↑a537034760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a537034760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537034760 a537034762 (by decide +kernel) (good_php_insert_witness (C := first) (U := a537034762) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u2149581322 a537034762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537034760 a537034762 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537034762) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u2149581322 a537034762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537034760 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537034760 a537034792 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537034792) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_2103 RUPResearch.KernelBase.u2149581322 a537034792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537034888 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537034888) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_3102 RUPResearch.KernelBase.u2149581322 a537034888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537035272 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537035272) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_0312 RUPResearch.KernelBase.u2149581322 a537035272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537036808 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537036808) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u2149581322 a537036808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537042952 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537042952) ((2,3),true) ((3,3),true) (good_php_transport p5_13204 p4_2301 RUPResearch.KernelBase.u2149581322 a537042952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537034760 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537034760 a537034760 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537034760 a537559048 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537559048) ((2,3),true) ((3,3),true) (good_php_transport p5_20314 p4_1023 RUPResearch.KernelBase.u2149581322 a537559048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a539131912 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539131912) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u2149581322 a539131912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a545423368 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545423368) ((3,3),true) ((4,1),false) (good_php_transport p5_21034 p4_3012 RUPResearch.KernelBase.u2149581322 a545423368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a570589192 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570589192) ((2,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0213 RUPResearch.KernelBase.u2149581322 a570589192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a671252488 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671252488) ((2,3),true) ((3,3),true) (good_php_transport p5_30214 p4_1203 RUPResearch.KernelBase.u2149581322 a671252488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537034760 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537034760 a2684518408 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684518408) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_3201 RUPResearch.KernelBase.u2149581322 a2684518408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a9126969352 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126969352) ((2,3),true) ((3,3),true) (good_php_transport p5_24031 p4_0123 RUPResearch.KernelBase.u550293209602 a9126969352 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a34896773128 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896773128) ((4,1),false) ((4,1),false) (good_php_transport p5_04231 p4_1023 RUPResearch.KernelBase.u550293209602 a34896773128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a137975988232 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137975988232) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u550293209602 a137975988232 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a550292848648 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292848648) ((2,3),true) ((3,3),true) (good_php_transport p5_14203 p4_3012 RUPResearch.KernelBase.u550293209602 a550292848648 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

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

theorem r61 : RobS (insert first (PHP 5 4)) 1 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41951240 a41951242 (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41951240 a41951242 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951272 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951272) ((3,2),true) ((3,3),true) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u2149581322 a41951272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951368 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951368) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_3102 RUPResearch.KernelBase.u2149581322 a41951368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951752 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951752) ((3,2),true) ((3,3),true) (good_php_transport p5_13024 p4_0213 RUPResearch.KernelBase.u2149581322 a41951752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41953288 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41953288) ((3,2),true) ((3,3),true) (good_php_transport p5_10324 p4_1203 RUPResearch.KernelBase.u2149581322 a41953288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41984008 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41984008) ((3,2),true) ((3,3),true) (good_php_transport p5_12304 p4_3201 RUPResearch.KernelBase.u2149581322 a41984008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42082312 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42082312) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u2149581322 a42082312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42475528 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42475528) ((3,2),true) ((3,3),true) (good_php_transport p5_20314 p4_1302 RUPResearch.KernelBase.u2149581322 a42475528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a44048392 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44048392) ((3,2),true) ((3,3),true) (good_php_transport p5_21304 p4_2301 RUPResearch.KernelBase.u2149581322 a44048392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951240 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a176168968 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176168968) ((3,2),true) ((3,3),true) (good_php_transport p5_30124 p4_1023 RUPResearch.KernelBase.u2149581322 a176168968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a578822152 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578822152) ((3,3),true) ((4,1),false) (good_php_transport p5_31024 p4_2013 RUPResearch.KernelBase.u2149581322 a578822152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a2189434888 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189434888) ((3,2),true) ((4,1),false) (good_php_transport p5_32014 p4_3012 RUPResearch.KernelBase.u2149581322 a2189434888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a8631885832 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8631885832) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u550293209602 a8631885832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a34401689608 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401689608) ((4,1),false) ((4,1),false) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u550293209602 a34401689608 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a137480904712 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480904712) ((3,2),true) ((3,3),true) (good_php_transport p5_14302 p4_2013 RUPResearch.KernelBase.u550293209602 a137480904712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a549797765128 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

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

def a9135196162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a34904999938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a37052483586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a137984215042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,2),false)}

theorem r62 : RobS (insert first (PHP 5 4)) 1 (↑a545261570 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a545261570 a37052483586 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37052483586) ((4,1),false) ((4,1),false) good37052483586 (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a9135196162 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135196162) ((3,3),true) ((4,1),false) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u550293209602 a9135196162 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a34904999938 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904999938) ((4,1),false) ((4,1),false) (good_php_transport p5_14032 p4_1023 RUPResearch.KernelBase.u550293209602 a34904999938 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a137984215042 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137984215042) ((3,3),true) ((4,1),false) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u550293209602 a137984215042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a550301075458 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301075458) ((3,3),true) ((4,1),false) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u550293209602 a550301075458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a2147622920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147622922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147622952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147623048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147623432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147624968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147655688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((3,3),false)}

def a2148147208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,1),false),((3,3),false)}

def a2149720072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,2),false),((3,3),false)}

def a2156011528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false),((3,3),false)}

def a2181177352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false),((3,3),false)}

def a2281840648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,1),false),((3,3),false)}

def a2684493832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,2),false),((3,3),false)}

def a36507361288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a551903436808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,3),false)}

theorem r63 : RobS (insert first (PHP 5 4)) 1 (↑a2147622920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2147622920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147622920 a2147622922 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622922) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2149581322 a2147622922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147622920 a2147622922 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622922) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2149581322 a2147622922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2147622952 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622952) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u2149581322 a2147622952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147623048 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147623048) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_3102 RUPResearch.KernelBase.u2149581322 a2147623048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147623432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147623432) ((2,3),true) ((3,2),true) (good_php_transport p5_12034 p4_0213 RUPResearch.KernelBase.u2149581322 a2147623432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147624968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147624968) ((2,3),true) ((3,2),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u2149581322 a2147624968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2147655688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147655688) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_3201 RUPResearch.KernelBase.u2149581322 a2147655688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2148147208 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2148147208) ((2,3),true) ((3,2),true) (good_php_transport p5_20134 p4_1023 RUPResearch.KernelBase.u2149581322 a2148147208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2149720072 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149720072) ((2,3),true) ((3,2),true) (good_php_transport p5_21034 p4_2013 RUPResearch.KernelBase.u2149581322 a2149720072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2156011528 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156011528) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u2149581322 a2156011528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2181177352 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181177352) ((2,3),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u2149581322 a2181177352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2281840648 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281840648) ((2,3),true) ((3,2),true) (good_php_transport p5_30214 p4_1302 RUPResearch.KernelBase.u2149581322 a2281840648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2684493832 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684493832) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_2301 RUPResearch.KernelBase.u2149581322 a2684493832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a10737557512 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737557512) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u550293209602 a10737557512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a36507361288 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507361288) ((4,1),false) ((4,1),false) (good_php_transport p5_04213 p4_1023 RUPResearch.KernelBase.u550293209602 a36507361288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a139586576392 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586576392) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_2013 RUPResearch.KernelBase.u550293209602 a139586576392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a551903436808 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551903436808) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u550293209602 a551903436808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

#print axioms r63

end RUPResearch.KernelDominance7
