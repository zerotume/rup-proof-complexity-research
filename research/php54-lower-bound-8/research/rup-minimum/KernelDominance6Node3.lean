import KernelDominance6Node2

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a139586568200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586570248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586576392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586600968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139587092488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139588665352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false),((4,2),false)}

def a139594956808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620122632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720785928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a140123439112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176502792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946306568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,1),false),((4,2),false)}

def a689342382088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r48 : RobS (insert first (PHP 5 4)) 1 (↑a139586568200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586568200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586568200 a139586568202 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568202) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u2149581322 a139586568202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586568200 a139586568202 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568202) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u2149581322 a139586568202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a139586568232 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568232) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_2103 RUPResearch.KernelBase.u2149581322 a139586568232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568328 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568328) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_3102 RUPResearch.KernelBase.u2149581322 a139586568328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568712 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568712) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_0123 RUPResearch.KernelBase.u550293209602 a139586568712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586570248 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586570248) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u550293209602 a139586570248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586576392 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586576392) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_2013 RUPResearch.KernelBase.u550293209602 a139586576392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586600968 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586600968) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_3012 RUPResearch.KernelBase.u550293209602 a139586600968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a139587092488 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139587092488) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_1023 RUPResearch.KernelBase.u2149581322 a139587092488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139588665352 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588665352) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u2149581322 a139588665352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139594956808 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594956808) ((3,2),true) ((4,1),true) (good_php_transport p5_23041 p4_3012 RUPResearch.KernelBase.u2149581322 a139594956808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139620122632 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620122632) ((2,3),true) ((3,2),true) (good_php_transport p5_32041 p4_0312 RUPResearch.KernelBase.u2149581322 a139620122632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139720785928 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720785928) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_1302 RUPResearch.KernelBase.u2149581322 a139720785928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a140123439112 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123439112) ((2,3),true) ((4,1),true) (good_php_transport p5_34201 p4_2301 RUPResearch.KernelBase.u2149581322 a140123439112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a148176502792 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176502792) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_0213 RUPResearch.KernelBase.u2149581322 a148176502792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a173946306568 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946306568) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_1203 RUPResearch.KernelBase.u2149581322 a173946306568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a689342382088 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342382088) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_3201 RUPResearch.KernelBase.u2149581322 a689342382088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a139586961410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586963458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586969602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586994178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139587092482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139589058562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a139595350018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620515842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a139721179138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a140123832322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176896002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946699778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a689342775298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r49 : RobS (insert first (PHP 5 4)) 1 (↑a139586961410 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586961410 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586961410 a139586961418 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961418) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u2149581322 a139586961418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a139586961418 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961418) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u2149581322 a139586961418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961442 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961442) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_2013 RUPResearch.KernelBase.u2149581322 a139586961442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961538 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961538) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_3012 RUPResearch.KernelBase.u2149581322 a139586961538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961922 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961922) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_0123 RUPResearch.KernelBase.u550293209602 a139586961922 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586963458 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586963458) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_1023 RUPResearch.KernelBase.u550293209602 a139586963458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586969602 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586969602) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_2013 RUPResearch.KernelBase.u550293209602 a139586969602 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586994178 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586994178) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_3012 RUPResearch.KernelBase.u550293209602 a139586994178 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139587092482 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139587092482) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_0123 RUPResearch.KernelBase.u2149581322 a139587092482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a139589058562 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139589058562) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_2103 RUPResearch.KernelBase.u2149581322 a139589058562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139595350018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139595350018) ((3,2),true) ((4,1),true) (good_php_transport p5_23041 p4_3102 RUPResearch.KernelBase.u2149581322 a139595350018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139620515842 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620515842) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_0312 RUPResearch.KernelBase.u2149581322 a139620515842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139721179138 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139721179138) ((2,3),true) ((3,2),true) (good_php_transport p5_32041 p4_1302 RUPResearch.KernelBase.u2149581322 a139721179138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a140123832322 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123832322) ((2,3),true) ((4,1),true) (good_php_transport p5_34021 p4_2301 RUPResearch.KernelBase.u2149581322 a140123832322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a148176896002 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176896002) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_0213 RUPResearch.KernelBase.u2149581322 a148176896002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a173946699778 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946699778) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_1203 RUPResearch.KernelBase.u2149581322 a173946699778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a689342775298 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342775298) ((2,3),true) ((3,2),true) (good_php_transport p5_43021 p4_3201 RUPResearch.KernelBase.u2149581322 a689342775298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549890162720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890163232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890164768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890170912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890195488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890687008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a549892259872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549898551328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a549923717152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,1),false),((4,3),false)}

def a550427033632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a552037646368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a558480097312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a584249901088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a687329116192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r50 : RobS (insert first (PHP 5 4)) 1 (↑a549890162720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549890162720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890162720 a549890162722 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890162722) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0213 RUPResearch.KernelBase.u2149581322 a549890162722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890162720 a549890162722 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890162722) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0213 RUPResearch.KernelBase.u2149581322 a549890162722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162728 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890162728) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1203 RUPResearch.KernelBase.u2149581322 a549890162728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162720 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162720 a549890162848 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890162848) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_3201 RUPResearch.KernelBase.u2149581322 a549890162848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890163232 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890163232) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_0123 RUPResearch.KernelBase.u550293209602 a549890163232 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890164768 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890164768) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_1023 RUPResearch.KernelBase.u550293209602 a549890164768 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890170912 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890170912) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2013 RUPResearch.KernelBase.u550293209602 a549890170912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890195488 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890195488) ((2,3),true) ((3,2),true) (good_php_transport p5_14230 p4_3012 RUPResearch.KernelBase.u550293209602 a549890195488 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162720 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162720 a549890687008 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890687008) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u2149581322 a549890687008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549892259872 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892259872) ((2,3),true) ((3,2),true) (good_php_transport p5_20341 p4_2013 RUPResearch.KernelBase.u2149581322 a549892259872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549898551328 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549898551328) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u2149581322 a549898551328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549923717152 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923717152) ((2,3),true) ((3,2),true) (good_php_transport p5_32041 p4_0123 RUPResearch.KernelBase.u2149581322 a549923717152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162720 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162720 a550427033632 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550427033632) ((2,3),true) ((3,3),true) (good_php_transport p5_30241 p4_2103 RUPResearch.KernelBase.u2149581322 a550427033632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a552037646368 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552037646368) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_3102 RUPResearch.KernelBase.u2149581322 a552037646368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a558480097312 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558480097312) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_0312 RUPResearch.KernelBase.u2149581322 a558480097312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a584249901088 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584249901088) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_1302 RUPResearch.KernelBase.u2149581322 a584249901088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a687329116192 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687329116192) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_2301 RUPResearch.KernelBase.u2149581322 a687329116192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162720 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a550292815880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292815882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292815912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292816008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292816392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292817928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292824072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292848648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,3),false)}

def a550293340168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550294913032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301204488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326370312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,2),false),((4,3),false)}

def a550427033608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a552440299528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false),((4,3),false)}

def a558882750472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652554248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,1),false),((4,3),false)}

def a687731769352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r51 : RobS (insert first (PHP 5 4)) 1 (↑a550292815880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a550292815880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292815880 a550292815882 (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292815882) ((2,3),true) ((3,3),true) (good_php_transport p5_02341 p4_0123 RUPResearch.KernelBase.u2149581322 a550292815882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292815880 a550292815882 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292815882) ((2,3),true) ((3,3),true) (good_php_transport p5_02341 p4_0123 RUPResearch.KernelBase.u2149581322 a550292815882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292815880 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815880 a550292815912 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292815912) ((2,3),true) ((3,3),true) (good_php_transport p5_03241 p4_2103 RUPResearch.KernelBase.u2149581322 a550292815912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292816008 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292816008) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_3102 RUPResearch.KernelBase.u2149581322 a550292816008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292816392 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292816392) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_0123 RUPResearch.KernelBase.u550293209602 a550292816392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292817928 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292817928) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u550293209602 a550292817928 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292824072 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292824072) ((2,3),true) ((3,3),true) (good_php_transport p5_13204 p4_2013 RUPResearch.KernelBase.u550293209602 a550292824072 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292848648 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292848648) ((2,3),true) ((3,3),true) (good_php_transport p5_14203 p4_3012 RUPResearch.KernelBase.u550293209602 a550292848648 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292815880 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815880 a550293340168 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293340168) ((2,3),true) ((3,3),true) (good_php_transport p5_20341 p4_1023 RUPResearch.KernelBase.u2149581322 a550293340168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550294913032 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294913032) ((2,3),true) ((3,3),true) (good_php_transport p5_23041 p4_2013 RUPResearch.KernelBase.u2149581322 a550294913032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550301204488 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301204488) ((3,3),true) ((4,1),true) (good_php_transport p5_24031 p4_3012 RUPResearch.KernelBase.u2149581322 a550301204488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550326370312 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326370312) ((2,3),true) ((3,3),true) (good_php_transport p5_32041 p4_0213 RUPResearch.KernelBase.u2149581322 a550326370312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550427033608 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550427033608) ((2,3),true) ((3,3),true) (good_php_transport p5_30241 p4_1203 RUPResearch.KernelBase.u2149581322 a550427033608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292815880 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815880 a552440299528 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440299528) ((2,3),true) ((4,1),true) (good_php_transport p5_34201 p4_3201 RUPResearch.KernelBase.u2149581322 a552440299528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a558882750472 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882750472) ((2,3),true) ((3,3),true) (good_php_transport p5_42031 p4_0312 RUPResearch.KernelBase.u2149581322 a558882750472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a584652554248 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652554248) ((2,3),true) ((3,3),true) (good_php_transport p5_40231 p4_1302 RUPResearch.KernelBase.u2149581322 a584652554248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a687731769352 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687731769352) ((2,3),true) ((3,3),true) (good_php_transport p5_43201 p4_2301 RUPResearch.KernelBase.u2149581322 a687731769352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292815880 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a549892128770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892129282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892130818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892136962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892161538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892259842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892653058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549900517378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,1),false),((4,3),false)}

def a549925683202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550428999682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,2),false),((4,3),false)}

def a552039612418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a558482063362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,0),false),((4,3),false)}

def a584251867138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,1),false),((4,3),false)}

def a687331082242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r52 : RobS (insert first (PHP 5 4)) 1 (↑a549892128770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549892128770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549892128770 a549892128778 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892128778) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1023 RUPResearch.KernelBase.u2149581322 a549892128778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549892128770 a549892128770 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128770 a549892128778 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892128778) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1023 RUPResearch.KernelBase.u2149581322 a549892128778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128802 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892128802) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_2013 RUPResearch.KernelBase.u2149581322 a549892128802 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128898 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892128898) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_3012 RUPResearch.KernelBase.u2149581322 a549892128898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892129282 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892129282) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u550293209602 a549892129282 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892130818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892130818) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_1023 RUPResearch.KernelBase.u550293209602 a549892130818 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892136962 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892136962) ((2,3),true) ((3,2),true) (good_php_transport p5_12034 p4_2013 RUPResearch.KernelBase.u550293209602 a549892136962 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892161538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892161538) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_3012 RUPResearch.KernelBase.u550293209602 a549892161538 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892259842 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892259842) ((2,3),true) ((3,2),true) (good_php_transport p5_20341 p4_0213 RUPResearch.KernelBase.u2149581322 a549892259842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892653058 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892653058) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_1203 RUPResearch.KernelBase.u2149581322 a549892653058 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128770 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128770 a549900517378 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549900517378) ((3,2),true) ((3,3),true) (good_php_transport p5_24031 p4_3201 RUPResearch.KernelBase.u2149581322 a549900517378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549925683202 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549925683202) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_0123 RUPResearch.KernelBase.u2149581322 a549925683202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128770 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128770 a550428999682 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550428999682) ((2,3),true) ((3,3),true) (good_php_transport p5_32041 p4_2103 RUPResearch.KernelBase.u2149581322 a550428999682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a552039612418 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552039612418) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_3102 RUPResearch.KernelBase.u2149581322 a552039612418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a558482063362 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558482063362) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_0312 RUPResearch.KernelBase.u2149581322 a558482063362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a584251867138 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584251867138) ((2,3),true) ((3,2),true) (good_php_transport p5_43021 p4_1302 RUPResearch.KernelBase.u2149581322 a584251867138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a687331082242 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687331082242) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_2301 RUPResearch.KernelBase.u2149581322 a687331082242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128770 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a550293209090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293211138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293217282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293241858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293340162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550295306242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301597698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326763522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a550427426818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,2),false),((4,3),false)}

def a552440692738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a558883143682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652947458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a687732162562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r53 : RobS (insert first (PHP 5 4)) 1 (↑a550293209090 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a550293209090 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550293209090 a550293209098 (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209098) ((2,3),true) ((3,3),true) (good_php_transport p5_02341 p4_1023 RUPResearch.KernelBase.u2149581322 a550293209098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550293209090 a550293209090 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209090 a550293209098 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209098) ((2,3),true) ((3,3),true) (good_php_transport p5_02341 p4_1023 RUPResearch.KernelBase.u2149581322 a550293209098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209122 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209122) ((2,3),true) ((3,3),true) (good_php_transport p5_03241 p4_2013 RUPResearch.KernelBase.u2149581322 a550293209122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209218 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209218) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_3012 RUPResearch.KernelBase.u2149581322 a550293209218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209602 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209602) ((2,3),true) ((3,3),true) RUPResearch.KernelBase.good550293209602 (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293211138 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293211138) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_1023 RUPResearch.KernelBase.u550293209602 a550293211138 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293217282 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293217282) ((2,3),true) ((3,3),true) (good_php_transport p5_13024 p4_2013 RUPResearch.KernelBase.u550293209602 a550293217282 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293241858 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293241858) ((2,3),true) ((3,3),true) (good_php_transport p5_14023 p4_3012 RUPResearch.KernelBase.u550293209602 a550293241858 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293340162 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293340162) ((2,3),true) ((3,3),true) (good_php_transport p5_20341 p4_0123 RUPResearch.KernelBase.u2149581322 a550293340162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209090 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209090 a550295306242 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550295306242) ((2,3),true) ((3,3),true) (good_php_transport p5_23041 p4_2103 RUPResearch.KernelBase.u2149581322 a550295306242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550301597698 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301597698) ((3,3),true) ((4,1),true) (good_php_transport p5_24031 p4_3102 RUPResearch.KernelBase.u2149581322 a550301597698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550326763522 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326763522) ((2,3),true) ((3,3),true) (good_php_transport p5_30241 p4_0213 RUPResearch.KernelBase.u2149581322 a550326763522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550427426818 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550427426818) ((2,3),true) ((3,3),true) (good_php_transport p5_32041 p4_1203 RUPResearch.KernelBase.u2149581322 a550427426818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209090 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209090 a552440692738 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440692738) ((2,3),true) ((4,1),true) (good_php_transport p5_34021 p4_3201 RUPResearch.KernelBase.u2149581322 a552440692738 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a558883143682 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558883143682) ((2,3),true) ((3,3),true) (good_php_transport p5_40231 p4_0312 RUPResearch.KernelBase.u2149581322 a558883143682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a584652947458 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652947458) ((2,3),true) ((3,3),true) (good_php_transport p5_42031 p4_1302 RUPResearch.KernelBase.u2149581322 a584652947458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a687732162562 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687732162562) ((2,3),true) ((3,3),true) (good_php_transport p5_43021 p4_2301 RUPResearch.KernelBase.u2149581322 a687732162562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209090 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a10485920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false)}

def a10486432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((2,2),false),((2,3),false)}

def a10487968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((2,2),false),((2,3),false)}

def a10494112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((2,3),false)}

def a10518688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,2),false),((2,3),false)}

def a44040352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((3,0),false)}

def a144703648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((3,1),false)}

def a547356832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((3,2),false)}

def a2157969568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((3,3),false)}

def a8600420512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((4,0),false)}

def a34370224288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((4,1),false)}

def a43128326825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43128523430 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a137449439392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((4,2),false)}

def a549766299808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((4,3),false)}

theorem r54 : RobS (insert first (PHP 5 4)) 1 (↑a10485920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10485920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10485920 a43128523430 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128523430) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128523430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10485920 a43128523430 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128523430) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128523430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a43128326825 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128326825) ((3,2),true) ((3,3),true) (good_php_transport p5_20134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128326825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10485920 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485920 a10485920 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485920 a10486432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10486432) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u2099722 a10486432 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10487968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10487968) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2310 RUPResearch.KernelBase.u2099722 a10487968 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10494112 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10494112) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u133642 a10494112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10518688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10518688) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_3201 RUPResearch.KernelBase.u133642 a10518688 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a43128326825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128326825) ((3,2),true) ((3,3),true) (good_php_transport p5_20134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128326825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a43128523430 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128523430) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128523430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10485920 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485920 a10485920 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485920 a44040352 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44040352) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_2301 RUPResearch.KernelBase.u2099722 a44040352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a144703648 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a144703648) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_2310 RUPResearch.KernelBase.u2099722 a144703648 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a547356832 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a547356832) ((3,3),true) ((4,1),true) (good_php_transport p5_02314 p4_2301 RUPResearch.KernelBase.u133642 a547356832 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a2157969568 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2157969568) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_3201 RUPResearch.KernelBase.u133642 a2157969568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a8600420512 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8600420512) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_2301 RUPResearch.KernelBase.u2099722 a8600420512 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a34370224288 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34370224288) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_2310 RUPResearch.KernelBase.u2099722 a34370224288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a137449439392 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137449439392) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_2301 RUPResearch.KernelBase.u133642 a137449439392 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a549766299808 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549766299808) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3201 RUPResearch.KernelBase.u133642 a549766299808 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a8913032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,1),false),((2,3),false)}

def a8915080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false)}

def a8921224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,1),false),((2,3),false)}

def a8945800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,1),false),((2,3),false)}

def a42467464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,0),false)}

def a143130760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,1),false)}

def a545783944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,2),false)}

def a2156396680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,3),false)}

def a8598847624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,0),false)}

def a34368651400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,1),false)}

def a137447866504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,2),false)}

def a146609414825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146610397850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a549764726920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,3),false)}

theorem r55 : RobS (insert first (PHP 5 4)) 1 (↑a8913032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8913032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8913032 a146610397850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8913032 a146610397850 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a146609414825 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,3),true) ((4,1),true) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a8913544 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8913544) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u2099722 a8913544 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8915080 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8915080) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u133642 a8915080 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8921224 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8921224) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_1320 RUPResearch.KernelBase.u2099722 a8921224 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8945800 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8945800) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_3102 RUPResearch.KernelBase.u133642 a8945800 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a146609414825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,3),true) ((4,1),true) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a146610397850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a42467464 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42467464) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u2099722 a42467464 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a143130760 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a143130760) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u133642 a143130760 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a545783944 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545783944) ((3,3),true) ((4,1),true) (good_php_transport p5_02314 p4_1320 RUPResearch.KernelBase.u2099722 a545783944 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a2156396680 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156396680) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_3102 RUPResearch.KernelBase.u133642 a2156396680 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8598847624 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598847624) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u2099722 a8598847624 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a34368651400 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368651400) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u133642 a34368651400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a137447866504 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447866504) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_1320 RUPResearch.KernelBase.u2099722 a137447866504 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a549764726920 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764726920) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3102 RUPResearch.KernelBase.u133642 a549764726920 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2621480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false)}

def a2621992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,1),false),((2,2),false)}

def a2623528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((2,2),false)}

def a2629672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,1),false),((2,2),false)}

def a2654248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false),((2,2),false)}

def a36175912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,0),false)}

def a136839208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a539492392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,2),false)}

def a2150105128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,3),false)}

def a8592556072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,0),false)}

def a34362359848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,1),false)}

def a137441574952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,2),false)}

def a549758435368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,3),false)}

def a560533766825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560537895530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r56 : RobS (insert first (PHP 5 4)) 1 (↑a2621480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2621480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621480 a560537895530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621480 a560537895530 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621480 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a2621480 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a560533766825 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2621992) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u2099722 a2621992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2623528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2623528) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u133642 a2623528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2629672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2629672) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_2103 RUPResearch.KernelBase.u133642 a2629672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2654248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2654248) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1230 RUPResearch.KernelBase.u2099722 a2654248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a560533766825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621480 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a2621480 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a560537895530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a36175912 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36175912) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u2099722 a36175912 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a136839208 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136839208) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u133642 a136839208 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a539492392 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539492392) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_2103 RUPResearch.KernelBase.u133642 a539492392 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2150105128 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2150105128) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u2099722 a2150105128 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a8592556072 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592556072) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u2099722 a8592556072 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a34362359848 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34362359848) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u133642 a34362359848 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a137441574952 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441574952) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2103 RUPResearch.KernelBase.u133642 a137441574952 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a549758435368 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758435368) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u2099722 a549758435368 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a8519810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false)}

def a8520322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,0),false),((2,3),false)}

def a8528002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,3),false)}

def a42074242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,0),false)}

def a142737538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,1),false)}

def a545390722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,2),false)}

def a2156003458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,3),false)}

def a8598454402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,0),false)}

def a34368258178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,1),false)}

def a137447473282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,2),false)}

def a172479883430 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172480669850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a549764333698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,3),false)}

theorem r57 : RobS (insert first (PHP 5 4)) 1 (↑a8519810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8519810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519810 a172480669850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((3,3),true) ((4,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519810 a8519810 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a172480669850 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((3,3),true) ((4,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a172479883430 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((3,3),true) ((4,3),true) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a8520322 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8520322) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u133642 a8520322 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8521858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8521858) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u2099722 a8521858 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8528002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8528002) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_0321 RUPResearch.KernelBase.u2099722 a8528002 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8552578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8552578) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_3012 RUPResearch.KernelBase.u133642 a8552578 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a172479883430 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((3,3),true) ((4,3),true) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a172480669850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((3,3),true) ((4,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a42074242 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42074242) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u133642 a42074242 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a142737538 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142737538) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u2099722 a142737538 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a545390722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545390722) ((3,3),true) ((4,1),true) (good_php_transport p5_02314 p4_0321 RUPResearch.KernelBase.u2099722 a545390722 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a2156003458 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156003458) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_3012 RUPResearch.KernelBase.u133642 a2156003458 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8598454402 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598454402) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u133642 a8598454402 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a34368258178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368258178) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u2099722 a34368258178 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a137447473282 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447473282) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_0321 RUPResearch.KernelBase.u2099722 a137447473282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a549764333698 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764333698) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3012 RUPResearch.KernelBase.u133642 a549764333698 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2228258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false)}

def a2228770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,2),false)}

def a2230306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,0),false),((2,2),false)}

def a2236450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,2),false)}

def a2261026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,0),false),((2,2),false)}

def a35782690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((3,0),false)}

def a136445986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((3,1),false)}

def a539099170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((3,2),false)}

def a2149711906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((3,3),false)}

def a8592162850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((4,0),false)}

def a34361966626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((4,1),false)}

def a137441181730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((4,2),false)}

def a549758042146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((4,3),false)}

def a586404235430 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586408167530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r58 : RobS (insert first (PHP 5 4)) 1 (↑a2228258 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2228258 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2228258 a586408167530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((3,2),true) ((4,2),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2228258 a2228258 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228258 a586408167530 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((3,2),true) ((4,2),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2228258 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228258 a586404235430 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586404235430) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u689889647210 a586404235430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2228770 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2228770) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u133642 a2228770 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2230306 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2230306) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u2099722 a2230306 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2236450 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2236450) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_2013 RUPResearch.KernelBase.u133642 a2236450 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2261026 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2261026) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0231 RUPResearch.KernelBase.u2099722 a2261026 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2228258 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228258 a586404235430 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586404235430) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u689889647210 a586404235430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2228258 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228258 a586408167530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((3,2),true) ((4,2),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a35782690 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35782690) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0213 RUPResearch.KernelBase.u133642 a35782690 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a136445986 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136445986) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0213 RUPResearch.KernelBase.u2099722 a136445986 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a539099170 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539099170) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_2013 RUPResearch.KernelBase.u133642 a539099170 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2149711906 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149711906) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0231 RUPResearch.KernelBase.u2099722 a2149711906 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a8592162850 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592162850) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u133642 a8592162850 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a34361966626 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361966626) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u2099722 a34361966626 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a137441181730 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441181730) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2013 RUPResearch.KernelBase.u133642 a137441181730 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a549758042146 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758042146) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0231 RUPResearch.KernelBase.u2099722 a549758042146 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a655370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false)}

def a655882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,1),false)}

def a657418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),false)}

def a663562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false),((2,1),false)}

def a688138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false),((2,1),false)}

def a34209802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a134873098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a537526282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,2),false)}

def a2148139018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,3),false)}

def a8590589962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a34360393738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,1),false)}

def a137439608842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,2),false)}

def a549756469258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,3),false)}

def a689886109850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r59 : RobS (insert first (PHP 5 4)) 1 (↑a655370 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a655370 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655370 a689886109850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655370 a655370 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a655370 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a655370 a689886109850 ((0,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a689886109850 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a655882 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655882) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u133642 a655882 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a657418 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a657418) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1023 RUPResearch.KernelBase.u133642 a657418 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a663562 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663562) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2099722 a663562 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a688138 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688138) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0132 RUPResearch.KernelBase.u2099722 a688138 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a655370 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a655370 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a689886109850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a655370 a689886109850 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a34209802 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34209802) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u133642 a34209802 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a134873098 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134873098) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u133642 a134873098 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a537526282 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537526282) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u2099722 a537526282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a2148139018 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2148139018) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u2099722 a2148139018 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a8590589962 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590589962) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u133642 a8590589962 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a34360393738 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34360393738) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u133642 a34360393738 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a137439608842 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439608842) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2099722 a137439608842 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a549756469258 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756469258) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u2099722 a549756469258 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a8724185120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724185122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724185128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724185248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724185632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724187168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724193312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724316192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false),((4,0),false)}

def a8724709408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false)}

def a8726282272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8757739552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a9261056032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a10871668768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a43083923488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a146163138592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a558479999008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,0),false),((4,3),false)}

theorem r60 : RobS (insert first (PHP 5 4)) 1 (↑a8724185120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8724185120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8724185120 a8724185122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185122) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u2149581322 a8724185122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8724185120 a8724185122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185122) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u2149581322 a8724185122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185128 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185128) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u2149581322 a8724185128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185120 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724185120 a8724185248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185248) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_3201 RUPResearch.KernelBase.u2149581322 a8724185248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185632) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_0312 RUPResearch.KernelBase.u2149581322 a8724185632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724187168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724187168) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_1302 RUPResearch.KernelBase.u2149581322 a8724187168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724193312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724193312) ((2,3),true) ((3,2),true) (good_php_transport p5_10432 p4_2301 RUPResearch.KernelBase.u2149581322 a8724193312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185120 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724185120 a8724316192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724316192) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0123 RUPResearch.KernelBase.u550293209602 a8724316192 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724709408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724709408) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u550293209602 a8724709408 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8726282272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726282272) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_2013 RUPResearch.KernelBase.u550293209602 a8726282272 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8732573728 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732573728) ((3,2),true) ((3,3),true) (good_php_transport p5_12430 p4_3012 RUPResearch.KernelBase.u550293209602 a8732573728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8757739552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757739552) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u2149581322 a8757739552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185120 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724185120 a9261056032 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261056032) ((2,3),true) ((3,3),true) (good_php_transport p5_30412 p4_2103 RUPResearch.KernelBase.u2149581322 a9261056032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a10871668768 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10871668768) ((2,3),true) ((3,2),true) (good_php_transport p5_31402 p4_3102 RUPResearch.KernelBase.u2149581322 a10871668768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185120 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724185120 a43083923488 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43083923488) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_1023 RUPResearch.KernelBase.u2149581322 a43083923488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a146163138592 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163138592) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_2013 RUPResearch.KernelBase.u2149581322 a146163138592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a558479999008 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558479999008) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_3012 RUPResearch.KernelBase.u2149581322 a558479999008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34393325600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393325602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393325608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393325728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393326112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393327648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393333792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393456672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,0),false),((4,1),false)}

def a34393849888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,0),false),((4,1),false)}

def a34395422752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34527543328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34930196512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,2),false),((4,1),false)}

def a36540809248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a42983260192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a171832279072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a584149139488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,1),false),((4,3),false)}

theorem r61 : RobS (insert first (PHP 5 4)) 1 (↑a34393325600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34393325600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34393325600 a34393325602 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393325602) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u2149581322 a34393325602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34393325600 a34393325602 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393325602) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u2149581322 a34393325602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393325608 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393325608) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_1203 RUPResearch.KernelBase.u2149581322 a34393325608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393325600 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393325600 a34393325728 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393325728) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_3201 RUPResearch.KernelBase.u2149581322 a34393325728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393326112 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393326112) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_0312 RUPResearch.KernelBase.u2149581322 a34393326112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393327648 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393327648) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_1302 RUPResearch.KernelBase.u2149581322 a34393327648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393333792 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393333792) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_2301 RUPResearch.KernelBase.u2149581322 a34393333792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393325600 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393325600 a34393456672 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393456672) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u550293209602 a34393456672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393849888 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393849888) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_1023 RUPResearch.KernelBase.u550293209602 a34393849888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34395422752 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395422752) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_2013 RUPResearch.KernelBase.u550293209602 a34395422752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34401714208 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401714208) ((3,2),true) ((3,3),true) (good_php_transport p5_12340 p4_3012 RUPResearch.KernelBase.u550293209602 a34401714208 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393325600 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393325600 a34527543328 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34527543328) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_1023 RUPResearch.KernelBase.u2149581322 a34527543328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34930196512 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34930196512) ((2,3),true) ((3,3),true) (good_php_transport p5_30412 p4_2013 RUPResearch.KernelBase.u2149581322 a34930196512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a36540809248 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36540809248) ((2,3),true) ((3,2),true) (good_php_transport p5_31402 p4_3012 RUPResearch.KernelBase.u2149581322 a36540809248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a42983260192 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983260192) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u2149581322 a42983260192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a34393325600 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393325600 a171832279072 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171832279072) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_2103 RUPResearch.KernelBase.u2149581322 a171832279072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34393325600 a584149139488 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149139488) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_3102 RUPResearch.KernelBase.u2149581322 a584149139488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a9126838280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126838282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126838312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126838408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126838792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126840328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126846472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126969352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,0),false)}

def a9127362568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9128935432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,2),false),((4,0),false)}

def a9160392712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9261056008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a11274321928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((3,3),false),((4,0),false)}

def a43486576648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,0),false),((4,1),false)}

def a146565791752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a558882652168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r62 : RobS (insert first (PHP 5 4)) 1 (↑a9126838280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9126838280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9126838280 a9126838282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838282) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u2149581322 a9126838282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9126838280 a9126838282 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838282) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u2149581322 a9126838282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838280 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126838280 a9126838312 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838312) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2103 RUPResearch.KernelBase.u2149581322 a9126838312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838408 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838408) ((2,3),true) ((3,3),true) (good_php_transport p5_01432 p4_3102 RUPResearch.KernelBase.u2149581322 a9126838408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838792 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838792) ((2,3),true) ((3,3),true) (good_php_transport p5_14032 p4_0312 RUPResearch.KernelBase.u2149581322 a9126838792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126840328 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126840328) ((2,3),true) ((3,3),true) (good_php_transport p5_10432 p4_1302 RUPResearch.KernelBase.u2149581322 a9126840328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126846472 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126846472) ((2,3),true) ((3,3),true) (good_php_transport p5_13402 p4_2301 RUPResearch.KernelBase.u2149581322 a9126846472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838280 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126838280 a9126969352 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126969352) ((2,3),true) ((3,3),true) (good_php_transport p5_24031 p4_0123 RUPResearch.KernelBase.u550293209602 a9126969352 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9127362568 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127362568) ((2,3),true) ((3,3),true) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u550293209602 a9127362568 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9128935432 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9128935432) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2013 RUPResearch.KernelBase.u550293209602 a9128935432 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9135226888 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135226888) ((3,3),true) ((4,1),true) (good_php_transport p5_12403 p4_3012 RUPResearch.KernelBase.u550293209602 a9135226888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9160392712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160392712) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u2149581322 a9160392712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9261056008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261056008) ((2,3),true) ((3,3),true) (good_php_transport p5_30412 p4_1203 RUPResearch.KernelBase.u2149581322 a9261056008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838280 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126838280 a11274321928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274321928) ((2,3),true) ((4,1),true) (good_php_transport p5_31402 p4_3201 RUPResearch.KernelBase.u2149581322 a11274321928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838280 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126838280 a43486576648 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43486576648) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_1023 RUPResearch.KernelBase.u2149581322 a43486576648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a146565791752 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146565791752) ((2,3),true) ((3,3),true) (good_php_transport p5_43012 p4_2013 RUPResearch.KernelBase.u2149581322 a146565791752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a558882652168 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882652168) ((2,3),true) ((3,3),true) (good_php_transport p5_41032 p4_3012 RUPResearch.KernelBase.u2149581322 a558882652168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34896642050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,1),false)}

def a34896642058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,2),false),((4,1),false)}

def a34896642082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,2),false),((4,1),false)}

def a34896642178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,2),false),((4,1),false)}

def a34896642562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((3,2),false),((4,1),false)}

def a34896644098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false),((4,1),false)}

def a34896650242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,2),false),((4,1),false)}

def a34896773122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a34897166338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false),((4,1),false)}

def a34898739202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,2),false),((4,1),false)}

def a34930196482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,2),false),((4,1),false)}

def a35030859778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a37044125698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a43486576642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,0),false),((4,1),false)}

def a172335595522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a584652455938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,1),false),((4,3),false)}

theorem r63 : RobS (insert first (PHP 5 4)) 1 (↑a34896642050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34896642050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34896642050 a34896642058 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896642058) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u2149581322 a34896642058 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34896642050 a34896642050 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896642050 a34896642058 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896642058) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u2149581322 a34896642058 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34896642082 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896642082) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2013 RUPResearch.KernelBase.u2149581322 a34896642082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34896642178 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896642178) ((2,3),true) ((3,3),true) (good_php_transport p5_01432 p4_3012 RUPResearch.KernelBase.u2149581322 a34896642178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34896642562 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896642562) ((2,3),true) ((3,3),true) (good_php_transport p5_10432 p4_0312 RUPResearch.KernelBase.u2149581322 a34896642562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34896644098 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896644098) ((2,3),true) ((3,3),true) (good_php_transport p5_14032 p4_1302 RUPResearch.KernelBase.u2149581322 a34896644098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34896650242 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896650242) ((2,3),true) ((3,3),true) (good_php_transport p5_13042 p4_2301 RUPResearch.KernelBase.u2149581322 a34896650242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34896642050 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896642050 a34896773122 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896773122) ((2,3),true) ((3,3),true) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u550293209602 a34896773122 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34897166338 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34897166338) ((2,3),true) ((3,3),true) (good_php_transport p5_24031 p4_1023 RUPResearch.KernelBase.u550293209602 a34897166338 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34898739202 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34898739202) ((2,3),true) ((3,3),true) (good_php_transport p5_23041 p4_2013 RUPResearch.KernelBase.u550293209602 a34898739202 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34905030658 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34905030658) ((3,3),true) ((4,2),true) (good_php_transport p5_12043 p4_3012 RUPResearch.KernelBase.u550293209602 a34905030658 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34930196482 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34930196482) ((2,3),true) ((3,3),true) (good_php_transport p5_30412 p4_0213 RUPResearch.KernelBase.u2149581322 a34930196482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a35030859778 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35030859778) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u2149581322 a35030859778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34896642050 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896642050 a37044125698 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37044125698) ((2,3),true) ((4,2),true) (good_php_transport p5_31042 p4_3201 RUPResearch.KernelBase.u2149581322 a37044125698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a43486576642 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43486576642) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_0123 RUPResearch.KernelBase.u2149581322 a43486576642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a34896642050 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896642050 a172335595522 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172335595522) ((2,3),true) ((3,3),true) (good_php_transport p5_43012 p4_2103 RUPResearch.KernelBase.u2149581322 a172335595522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896642050 a584652455938 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652455938) ((2,3),true) ((3,3),true) (good_php_transport p5_41032 p4_3102 RUPResearch.KernelBase.u2149581322 a584652455938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

#print axioms r63

end RUPResearch.KernelDominance6
