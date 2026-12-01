import KernelDominance6Node3

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137472540680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472540682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472540712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472540808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472541192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472542728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472548872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472671752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false),((4,2),false)}

def a137473064968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137474637832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,2),false)}

def a137606758408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138009411592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a139620024328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,3),false),((4,2),false)}

def a146062475272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a171832279048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a687228354568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r64 : RobS (insert first (PHP 5 4)) 1 (↑a137472540680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137472540680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472540680 a137472540682 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540682) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2149581322 a137472540682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472540680 a137472540682 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540682) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2149581322 a137472540682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137472540712 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540712) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2103 RUPResearch.KernelBase.u2149581322 a137472540712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540808 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540808) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_3102 RUPResearch.KernelBase.u2149581322 a137472540808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472541192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472541192) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_0312 RUPResearch.KernelBase.u2149581322 a137472541192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472542728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472542728) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_1302 RUPResearch.KernelBase.u2149581322 a137472542728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472548872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472548872) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_2301 RUPResearch.KernelBase.u2149581322 a137472548872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137472671752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472671752) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_0123 RUPResearch.KernelBase.u550293209602 a137472671752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137473064968 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473064968) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_1023 RUPResearch.KernelBase.u550293209602 a137473064968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137474637832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137474637832) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u550293209602 a137474637832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137480929288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480929288) ((3,2),true) ((3,3),true) (good_php_transport p5_12304 p4_3012 RUPResearch.KernelBase.u550293209602 a137480929288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137606758408 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606758408) ((2,3),true) ((3,2),true) (good_php_transport p5_30412 p4_1023 RUPResearch.KernelBase.u2149581322 a137606758408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a138009411592 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138009411592) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u2149581322 a138009411592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a139620024328 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620024328) ((2,3),true) ((3,2),true) (good_php_transport p5_31042 p4_3012 RUPResearch.KernelBase.u2149581322 a139620024328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a146062475272 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062475272) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u2149581322 a146062475272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a171832279048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171832279048) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_1203 RUPResearch.KernelBase.u2149581322 a171832279048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a687228354568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228354568) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_3201 RUPResearch.KernelBase.u2149581322 a687228354568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r65 : RobS (insert first (PHP 5 4)) 1 (↑a137573203970 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137573203970 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573203970 a137573203978 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573203978) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u2149581322 a137573203978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a137573203978 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573203978) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u2149581322 a137573203978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204002 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204002) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2013 RUPResearch.KernelBase.u2149581322 a137573204002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204098 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204098) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_3012 RUPResearch.KernelBase.u2149581322 a137573204098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204482 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204482) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_0312 RUPResearch.KernelBase.u2149581322 a137573204482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573206018 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573206018) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_1302 RUPResearch.KernelBase.u2149581322 a137573206018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573212162 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573212162) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_2301 RUPResearch.KernelBase.u2149581322 a137573212162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a137573335042 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335042) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0123 RUPResearch.KernelBase.u550293209602 a137573335042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573728258 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573728258) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u550293209602 a137573728258 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137575301122 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137575301122) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u550293209602 a137575301122 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137581592578 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581592578) ((3,2),true) ((3,3),true) (good_php_transport p5_12034 p4_3012 RUPResearch.KernelBase.u550293209602 a137581592578 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137606758402 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606758402) ((2,3),true) ((3,2),true) (good_php_transport p5_30412 p4_0123 RUPResearch.KernelBase.u2149581322 a137606758402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a138110074882 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110074882) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_2103 RUPResearch.KernelBase.u2149581322 a138110074882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a139720687618 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720687618) ((2,3),true) ((3,2),true) (good_php_transport p5_31042 p4_3102 RUPResearch.KernelBase.u2149581322 a139720687618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a146163138562 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163138562) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_0213 RUPResearch.KernelBase.u2149581322 a146163138562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a171932942338 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171932942338) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u2149581322 a171932942338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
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

theorem r66 : RobS (insert first (PHP 5 4)) 1 (↑a41120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a41120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41120 a43118143910 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143910) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143910 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41120 a43118143910 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143910) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143910 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a43118143145 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((2,3),true) ((3,2),true) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a41120 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41120 a41120 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41120 a43118143145 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((2,3),true) ((3,2),true) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a43118143910 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143910) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143910 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a41120 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41120 a41120 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41120 a172192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172192) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u2099722 a172192 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a565408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a565408) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2310 RUPResearch.KernelBase.u2099722 a565408 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a2138272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2138272) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2301 RUPResearch.KernelBase.u133642 a2138272 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a8429728 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8429728) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3201 RUPResearch.KernelBase.u133642 a8429728 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a33595552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33595552) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2301 RUPResearch.KernelBase.u2099722 a33595552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a134258848 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134258848) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2310 RUPResearch.KernelBase.u2099722 a134258848 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a536912032 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536912032) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2301 RUPResearch.KernelBase.u133642 a536912032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a2147524768 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147524768) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3201 RUPResearch.KernelBase.u133642 a2147524768 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a8589975712 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589975712) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2301 RUPResearch.KernelBase.u2099722 a8589975712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41120 a34359779488 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359779488) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2310 RUPResearch.KernelBase.u2099722 a34359779488 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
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

theorem r67 : RobS (insert first (PHP 5 4)) 1 (↑a34952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34952 a146601585050 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34952 a146601585050 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601581225 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601581225 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601585050 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a166024 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a166024) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u2099722 a166024 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a559240 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a559240) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u133642 a559240 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a2132104 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2132104) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u2099722 a2132104 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a8423560 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8423560) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3102 RUPResearch.KernelBase.u133642 a8423560 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a33589384 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33589384) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u2099722 a33589384 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a134252680 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134252680) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u133642 a134252680 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a536905864 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536905864) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u2099722 a536905864 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a2147518600 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147518600) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3102 RUPResearch.KernelBase.u133642 a2147518600 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a8589969544 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589969544) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u2099722 a8589969544 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34359773320 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359773320) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u133642 a34359773320 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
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

theorem r68 : RobS (insert first (PHP 5 4)) 1 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10280 a560535349610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10280 a560535349610 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535333545 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a560535333545 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535349610 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a141352 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a141352) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u2099722 a141352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a534568 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a534568) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u133642 a534568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2107432 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2107432) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u133642 a2107432 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8398888 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8398888) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u2099722 a8398888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a33564712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33564712) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u2099722 a33564712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a134228008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134228008) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u133642 a134228008 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a536881192 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536881192) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u133642 a536881192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2147493928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147493928) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u2099722 a2147493928 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8589944872 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589944872) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u2099722 a8589944872 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a34359748648 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359748648) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u133642 a34359748648 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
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

theorem r69 : RobS (insert first (PHP 5 4)) 1 (↑a33410 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a33410 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33410 a172472444570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33410 a33410 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a172472444570 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a172472441510 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33410 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a33410 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a172472441510 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a172472444570 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33410 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a164482 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a164482) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u133642 a164482 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a557698 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a557698) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u2099722 a557698 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a2130562 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2130562) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0321 RUPResearch.KernelBase.u2099722 a2130562 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a8422018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8422018) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u133642 a8422018 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33587842 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33587842) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u133642 a33587842 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a134251138 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134251138) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u2099722 a134251138 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a536904322 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536904322) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0321 RUPResearch.KernelBase.u2099722 a536904322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a2147517058 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147517058) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u133642 a2147517058 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a8589968002 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589968002) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u133642 a8589968002 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a34359771778 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359771778) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u2099722 a34359771778 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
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

theorem r70 : RobS (insert first (PHP 5 4)) 1 (↑a8738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8738 a586406209130 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((3,2),true) ((4,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8738 a8738 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8738 a586406209130 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((3,2),true) ((4,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8738 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8738 a586406193830 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406193830) ((3,2),true) ((4,2),true) (good_php_transport p5_10234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406193830 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8738 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8738 a586406193830 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406193830) ((3,2),true) ((4,2),true) (good_php_transport p5_10234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406193830 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8738 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8738 a586406209130 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((3,2),true) ((4,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a139810 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139810) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u133642 a139810 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a533026 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a533026) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u2099722 a533026 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a2105890 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2105890) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2013 RUPResearch.KernelBase.u133642 a2105890 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8397346 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8397346) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_0231 RUPResearch.KernelBase.u2099722 a8397346 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a33563170 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33563170) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u133642 a33563170 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a134226466 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134226466) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u2099722 a134226466 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a536879650 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536879650) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2013 RUPResearch.KernelBase.u133642 a536879650 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a2147492386 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147492386) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0231 RUPResearch.KernelBase.u2099722 a2147492386 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a8589943330 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589943330) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u133642 a8589943330 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8738 a34359747106 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359747106) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u2099722 a34359747106 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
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

theorem r71 : RobS (insert first (PHP 5 4)) 1 (↑a10737426440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10737426440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737426440 a10737426442 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426442) ((2,3),true) ((3,2),true) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u2149581322 a10737426442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737426440 a10737426442 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426442) ((2,3),true) ((3,2),true) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u2149581322 a10737426442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426440 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737426440 a10737426472 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426472) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_2103 RUPResearch.KernelBase.u2149581322 a10737426472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426568 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426568) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3102 RUPResearch.KernelBase.u2149581322 a10737426568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426952 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737426952) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_0213 RUPResearch.KernelBase.u2149581322 a10737426952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737428488 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737428488) ((2,3),true) ((3,2),true) (good_php_transport p5_10432 p4_1203 RUPResearch.KernelBase.u2149581322 a10737428488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426440 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737426440 a10737459208 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737459208) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_3201 RUPResearch.KernelBase.u2149581322 a10737459208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737557512 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737557512) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u550293209602 a10737557512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737950728 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737950728) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u550293209602 a10737950728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10739523592 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739523592) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_2013 RUPResearch.KernelBase.u550293209602 a10739523592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10745815048 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10745815048) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_3012 RUPResearch.KernelBase.u550293209602 a10745815048 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10770980872 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10770980872) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u2149581322 a10770980872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10871644168 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10871644168) ((2,3),true) ((3,2),true) (good_php_transport p5_30412 p4_1302 RUPResearch.KernelBase.u2149581322 a10871644168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a11274297352 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274297352) ((2,3),true) ((4,1),true) (good_php_transport p5_31402 p4_2301 RUPResearch.KernelBase.u2149581322 a11274297352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a10737426440 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737426440 a10737426440 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737426440 a45097164808 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097164808) ((2,3),true) ((3,2),true) (good_php_transport p5_40132 p4_1023 RUPResearch.KernelBase.u2149581322 a45097164808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a148176379912 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176379912) ((2,3),true) ((3,2),true) (good_php_transport p5_41032 p4_2013 RUPResearch.KernelBase.u2149581322 a148176379912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737426440 a560493240328 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560493240328) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_3012 RUPResearch.KernelBase.u2149581322 a560493240328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a36507230210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,1),false)}

def a36507230218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,3),false),((4,1),false)}

def a36507230242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,3),false),((4,1),false)}

def a36507230338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,3),false),((4,1),false)}

def a36507230722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((3,3),false),((4,1),false)}

def a36507232258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,3),false),((4,1),false)}

def a36507262978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,3),false),((4,1),false)}

def a36507361282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507754498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,3),false),((4,1),false)}

def a36515618818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,3),false),((4,1),false)}

def a36540784642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,3),false),((4,1),false)}

def a36641447938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((3,3),false),((4,1),false)}

def a37044101122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,2),false),((3,3),false),((4,1),false)}

def a45097164802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a173946183682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a586263044098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r72 : RobS (insert first (PHP 5 4)) 1 (↑a36507230210 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a36507230210 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36507230210 a36507230218 (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507230218) ((2,3),true) ((3,2),true) (good_php_transport p5_04132 p4_1023 RUPResearch.KernelBase.u2149581322 a36507230218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36507230210 a36507230210 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507230210 a36507230218 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507230218) ((2,3),true) ((3,2),true) (good_php_transport p5_04132 p4_1023 RUPResearch.KernelBase.u2149581322 a36507230218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507230242 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507230242) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_2013 RUPResearch.KernelBase.u2149581322 a36507230242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507230338 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507230338) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3012 RUPResearch.KernelBase.u2149581322 a36507230338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507230722 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507230722) ((2,3),true) ((3,2),true) (good_php_transport p5_10432 p4_0213 RUPResearch.KernelBase.u2149581322 a36507230722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507232258 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507232258) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_1203 RUPResearch.KernelBase.u2149581322 a36507232258 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507230210 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507230210 a36507262978 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507262978) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_3201 RUPResearch.KernelBase.u2149581322 a36507262978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507361282 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507361282) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u550293209602 a36507361282 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507754498 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507754498) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_1023 RUPResearch.KernelBase.u550293209602 a36507754498 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36509327362 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509327362) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_2013 RUPResearch.KernelBase.u550293209602 a36509327362 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36515618818 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36515618818) ((3,2),true) ((4,2),true) (good_php_transport p5_23041 p4_3012 RUPResearch.KernelBase.u550293209602 a36515618818 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36540784642 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36540784642) ((2,3),true) ((3,2),true) (good_php_transport p5_30412 p4_0312 RUPResearch.KernelBase.u2149581322 a36540784642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36641447938 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36641447938) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u2149581322 a36641447938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a37044101122 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37044101122) ((2,3),true) ((4,2),true) (good_php_transport p5_31042 p4_2301 RUPResearch.KernelBase.u2149581322 a37044101122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507230210 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507230210 a45097164802 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097164802) ((2,3),true) ((3,2),true) (good_php_transport p5_40132 p4_0123 RUPResearch.KernelBase.u2149581322 a45097164802 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a36507230210 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507230210 a173946183682 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946183682) ((2,3),true) ((3,2),true) (good_php_transport p5_41032 p4_2103 RUPResearch.KernelBase.u2149581322 a173946183682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507230210 a586263044098 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586263044098) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_3102 RUPResearch.KernelBase.u2149581322 a586263044098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r73 : RobS (insert first (PHP 5 4)) 1 (↑a139586439170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586439170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586439170 a139586439178 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439178) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_1023 RUPResearch.KernelBase.u2149581322 a139586439178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a139586439178 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439178) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_1023 RUPResearch.KernelBase.u2149581322 a139586439178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439202 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439202) ((2,3),true) ((3,2),true) (good_php_transport p5_04132 p4_2013 RUPResearch.KernelBase.u2149581322 a139586439202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439298 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439298) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_3012 RUPResearch.KernelBase.u2149581322 a139586439298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439682) ((2,3),true) ((3,2),true) (good_php_transport p5_10432 p4_0123 RUPResearch.KernelBase.u2149581322 a139586439682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a139586447362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586447362) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_2103 RUPResearch.KernelBase.u2149581322 a139586447362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586471938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586471938) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_3102 RUPResearch.KernelBase.u2149581322 a139586471938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586570242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586570242) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_0123 RUPResearch.KernelBase.u550293209602 a139586570242 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586963458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586963458) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_1023 RUPResearch.KernelBase.u550293209602 a139586963458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139588536322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588536322) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u550293209602 a139588536322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139594827778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594827778) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u550293209602 a139594827778 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139619993602 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139619993602) ((2,3),true) ((3,2),true) (good_php_transport p5_30142 p4_0312 RUPResearch.KernelBase.u2149581322 a139619993602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139720656898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720656898) ((2,3),true) ((3,2),true) (good_php_transport p5_31042 p4_1302 RUPResearch.KernelBase.u2149581322 a139720656898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a140123310082 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123310082) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u2149581322 a140123310082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a148176373762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176373762) ((2,3),true) ((3,2),true) (good_php_transport p5_40132 p4_0213 RUPResearch.KernelBase.u2149581322 a148176373762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a173946177538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946177538) ((2,3),true) ((3,2),true) (good_php_transport p5_41032 p4_1203 RUPResearch.KernelBase.u2149581322 a173946177538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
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

theorem r74 : RobS (insert first (PHP 5 4)) 1 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789376520 a549789376522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789376520 a549789376522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789376552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376552) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_2103 RUPResearch.KernelBase.u2149581322 a549789376552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376648) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3102 RUPResearch.KernelBase.u2149581322 a549789376648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789377032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789377032) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_0213 RUPResearch.KernelBase.u2149581322 a549789377032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789378568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789378568) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_1203 RUPResearch.KernelBase.u2149581322 a549789378568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789409288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789409288) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_3201 RUPResearch.KernelBase.u2149581322 a549789409288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789507592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789507592) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u550293209602 a549789507592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789900808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900808) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u550293209602 a549789900808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549791473672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791473672) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_2013 RUPResearch.KernelBase.u550293209602 a549791473672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549797765128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549923594248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923594248) ((2,3),true) ((3,2),true) (good_php_transport p5_30142 p4_1023 RUPResearch.KernelBase.u2149581322 a549923594248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a550326247432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326247432) ((2,3),true) ((3,3),true) (good_php_transport p5_31042 p4_2013 RUPResearch.KernelBase.u2149581322 a550326247432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a551936860168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551936860168) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u2149581322 a551936860168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a558379311112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379311112) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u2149581322 a558379311112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a584149114888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149114888) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_1302 RUPResearch.KernelBase.u2149581322 a584149114888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a687228329992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228329992) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_2301 RUPResearch.KernelBase.u2149581322 a687228329992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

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

theorem r75 : RobS (insert first (PHP 5 4)) 1 (↑a549890039810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549890039810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890039810 a549890039818 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890039818) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_1023 RUPResearch.KernelBase.u2149581322 a549890039818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890039810 a549890039810 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890039810 a549890039818 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890039818) ((2,3),true) ((3,2),true) (good_php_transport p5_03142 p4_1023 RUPResearch.KernelBase.u2149581322 a549890039818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039842 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890039842) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_2013 RUPResearch.KernelBase.u2149581322 a549890039842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039938 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890039938) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3012 RUPResearch.KernelBase.u2149581322 a549890039938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890040322 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890040322) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_0213 RUPResearch.KernelBase.u2149581322 a549890040322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890041858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890041858) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_1203 RUPResearch.KernelBase.u2149581322 a549890041858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039810 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890039810 a549890072578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890072578) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_3201 RUPResearch.KernelBase.u2149581322 a549890072578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890170882 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890170882) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u550293209602 a549890170882 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890564098 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890564098) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u550293209602 a549890564098 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549892136962 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892136962) ((2,3),true) ((3,2),true) (good_php_transport p5_12034 p4_2013 RUPResearch.KernelBase.u550293209602 a549892136962 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549898428418 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549898428418) ((3,2),true) ((3,3),true) (good_php_transport p5_24031 p4_3012 RUPResearch.KernelBase.u550293209602 a549898428418 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549923594242 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923594242) ((2,3),true) ((3,2),true) (good_php_transport p5_30142 p4_0123 RUPResearch.KernelBase.u2149581322 a549923594242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039810 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890039810 a550426910722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426910722) ((2,3),true) ((3,3),true) (good_php_transport p5_31042 p4_2103 RUPResearch.KernelBase.u2149581322 a550426910722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a552037523458 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552037523458) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_3102 RUPResearch.KernelBase.u2149581322 a552037523458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a558479974402 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558479974402) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_0312 RUPResearch.KernelBase.u2149581322 a558479974402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a584249778178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584249778178) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_1302 RUPResearch.KernelBase.u2149581322 a584249778178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a687328993282 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687328993282) ((2,3),true) ((3,2),true) (good_php_transport p5_41032 p4_2301 RUPResearch.KernelBase.u2149581322 a687328993282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890039810 a549890039810 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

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

theorem r76 : RobS (insert first (PHP 5 4)) 1 (↑a550292686850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a550292686850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292686850 a550292686858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686858) ((2,3),true) ((3,3),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u2149581322 a550292686858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a550292686858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686858) ((2,3),true) ((3,3),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u2149581322 a550292686858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686882) ((2,3),true) ((3,3),true) (good_php_transport p5_03142 p4_2013 RUPResearch.KernelBase.u2149581322 a550292686882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292686978) ((2,3),true) ((3,3),true) (good_php_transport p5_04132 p4_3012 RUPResearch.KernelBase.u2149581322 a550292686978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292687362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292687362) ((2,3),true) ((3,3),true) (good_php_transport p5_10342 p4_0123 RUPResearch.KernelBase.u2149581322 a550292687362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a550292695042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292695042) ((2,3),true) ((3,3),true) (good_php_transport p5_13042 p4_2103 RUPResearch.KernelBase.u2149581322 a550292695042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292719618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292719618) ((2,3),true) ((3,3),true) (good_php_transport p5_14032 p4_3102 RUPResearch.KernelBase.u2149581322 a550292719618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292817922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292817922) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u550293209602 a550292817922 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550293211138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293211138) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_1023 RUPResearch.KernelBase.u550293209602 a550293211138 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550294784002 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294784002) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u550293209602 a550294784002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550301075458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301075458) ((3,3),true) ((4,1),true) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u550293209602 a550301075458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550326241282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326241282) ((2,3),true) ((3,3),true) (good_php_transport p5_30142 p4_0213 RUPResearch.KernelBase.u2149581322 a550326241282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550426904578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426904578) ((2,3),true) ((3,3),true) (good_php_transport p5_31042 p4_1203 RUPResearch.KernelBase.u2149581322 a550426904578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292686850 a552440170498 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440170498) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_3201 RUPResearch.KernelBase.u2149581322 a552440170498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a558882621442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882621442) ((2,3),true) ((3,3),true) (good_php_transport p5_40132 p4_0312 RUPResearch.KernelBase.u2149581322 a558882621442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a584652425218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652425218) ((2,3),true) ((3,3),true) (good_php_transport p5_41032 p4_1302 RUPResearch.KernelBase.u2149581322 a584652425218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a687731640322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687731640322) ((2,3),true) ((3,3),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u2149581322 a687731640322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292686850 a550292686850 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a728030642690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728030642698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728030642722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728030642818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728030644738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728030650882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728030675458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728031166978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728032739842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728034869890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),true),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a728301183522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),true),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r77 : RobS (insert first (PHP 5 4)) 1 (↑a728030642690 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a728030642690 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a728030642690 a728030642698 (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030642698) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_1320 RUPResearch.KernelBase.u551912243818 a728030642698 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a728030642690 a728030642690 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a728030642690 a728030642698 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030642698) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_1320 RUPResearch.KernelBase.u551912243818 a728030642698 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728030642722 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030642722) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_2310 RUPResearch.KernelBase.u551912243818 a728030642722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728030642818 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030642818) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_3120 RUPResearch.KernelBase.u551911850602 a728030642818 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728030642690 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a728030642690 a728030644738 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030644738) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_1320 RUPResearch.KernelBase.u551912243818 a728030644738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728030650882 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030650882) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_2310 RUPResearch.KernelBase.u551912243818 a728030650882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728030675458 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728030675458) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_3120 RUPResearch.KernelBase.u551911850602 a728030675458 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728030642690 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a728030642690 a728031166978 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728031166978) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_1320 RUPResearch.KernelBase.u551912243818 a728031166978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728032739842 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728032739842) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_2310 RUPResearch.KernelBase.u551912243818 a728032739842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a728030642690 a728034869890 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728034869890) ((2,3),true) ((2,3),true) (good_php_transport p5_40132 p4_1230 u621170172010 a728034869890 (by decide +kernel) good621170172010) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728030642690 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a728030642690 a728435401250 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728435401250) ((3,2),true) ((3,2),true) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u689889647210 a728435401250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a728030642690 a728301183522 ((3,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728301183522) ((3,2),true) ((3,2),true) (good_php_transport p5_40132 p4_2130 u561055433322 a728301183522 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a728030642690 a728030642690 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a728030642690 a728030642690 ((4,0),true) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a728030642690 a728030642690 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a728030642690 a728030642690 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a728030642690 a728030642690 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a586901096456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901096458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901096488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901096584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901096968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901104648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901129224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901227528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586903193608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586905323656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),true),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a655622678568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r78 : RobS (insert first (PHP 5 4)) 1 (↑a586901096456 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a586901096456 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a586901096456 a586901096458 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901096458) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_0321 RUPResearch.KernelBase.u551912243818 a586901096458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a586901096456 a586901096458 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901096458) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_0321 RUPResearch.KernelBase.u551912243818 a586901096458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901096456 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586901096456 a586901096488 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901096488) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_2301 RUPResearch.KernelBase.u551912243818 a586901096488 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901096584 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901096584) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_3021 RUPResearch.KernelBase.u551911850602 a586901096584 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901096968 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901096968) ((2,3),true) ((4,2),true) (good_php_transport p5_31402 p4_0321 RUPResearch.KernelBase.u551912243818 a586901096968 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901096456 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586901096456 a586901104648 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901104648) ((2,3),true) ((4,2),true) (good_php_transport p5_31402 p4_2301 RUPResearch.KernelBase.u551912243818 a586901104648 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901129224 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901129224) ((2,3),true) ((4,2),true) (good_php_transport p5_31402 p4_3021 RUPResearch.KernelBase.u551911850602 a586901129224 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901227528 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586901227528) ((2,3),true) ((4,2),true) (good_php_transport p5_32401 p4_0321 RUPResearch.KernelBase.u551912243818 a586901227528 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901096456 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586901096456 a586903193608 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586903193608) ((2,3),true) ((4,2),true) (good_php_transport p5_32401 p4_2301 RUPResearch.KernelBase.u551912243818 a586903193608 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a586901096456 a586905323656 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586905323656) ((2,3),true) ((2,3),true) (good_php_transport p5_30142 p4_0231 u621170172010 a586905323656 (by decide +kernel) good621170172010) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901096456 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a586901096456 a586901096456 ((3,1),true) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586901096456 a586901096456 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586901096456 a586901096456 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586901096456 a664212613160 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901096456 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a586901096456 a655622678568 ((4,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655622678568) ((4,2),true) ((4,2),true) (good_php_transport p5_30142 p4_2031 u561055433322 a655622678568 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586901096456 a586901096456 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a726420029954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726420029962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726420029986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726420030082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726420032002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726420038146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726420062722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726420554242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726422127106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a727502193282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,2),false),((3,3),true),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r79 : RobS (insert first (PHP 5 4)) 1 (↑a726420029954 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a726420029954 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a726420029954 a726420029962 (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420029962) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_1230 RUPResearch.KernelBase.u551912243818 a726420029962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a726420029954 a726420029954 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726420029954 a726420029962 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420029962) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_1230 RUPResearch.KernelBase.u551912243818 a726420029962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726420029986 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420029986) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_2130 RUPResearch.KernelBase.u551911850602 a726420029986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726420030082 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420030082) ((2,3),true) ((3,3),true) (good_php_transport p5_43012 p4_2310 RUPResearch.KernelBase.u551912243818 a726420030082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726420029954 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726420029954 a726420032002 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420032002) ((2,3),true) ((3,3),true) (good_php_transport p5_41302 p4_1230 RUPResearch.KernelBase.u551912243818 a726420032002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726420038146 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420038146) ((2,3),true) ((3,3),true) (good_php_transport p5_41302 p4_2130 RUPResearch.KernelBase.u551911850602 a726420038146 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726420062722 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420062722) ((2,3),true) ((3,3),true) (good_php_transport p5_43102 p4_2310 RUPResearch.KernelBase.u551912243818 a726420062722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726420029954 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726420029954 a726420554242 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726420554242) ((2,3),true) ((3,3),true) (good_php_transport p5_42301 p4_1230 RUPResearch.KernelBase.u551912243818 a726420554242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726422127106 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422127106) ((2,3),true) ((3,3),true) (good_php_transport p5_42301 p4_2130 RUPResearch.KernelBase.u551911850602 a726422127106 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a727502193282 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727502193282) ((3,3),true) ((3,3),true) (good_php_transport p5_40132 p4_3120 u561055433322 a727502193282 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726420029954 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726420029954 a727636411010 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727636411010) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u689889647210 a727636411010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726420029954 a726420029954 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a726420029954 a727502193282 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727502193282) ((3,3),true) ((3,3),true) (good_php_transport p5_40132 p4_3120 u561055433322 a727502193282 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inr (branch_weaken a726420029954 a726420029954 ((4,0),true) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726420029954 a726420029954 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726420029954 a726420029954 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726420029954 a726420029954 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

#print axioms r79

end RUPResearch.KernelDominance6
