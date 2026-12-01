import KernelDominance8Node0

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a10739515400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739517448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739523592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739548168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739646472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10740039688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10747904008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,3),false),((4,0),false)}

def a10773069832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10873733128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a11276386312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((3,3),false),((4,0),false)}

def a45099253768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148178468872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a560495329288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r16 : RobS (insert first (PHP 5 4)) 1 (↑a10739515400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10739515400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10739515400 a10739515402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515402) ((2,3),true) ((3,2),false) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u2149581322 a10739515402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10739515400 a10739515402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515402) ((2,3),true) ((3,2),false) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u2149581322 a10739515402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10739515432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515432) ((2,3),true) ((3,2),false) (good_php_transport p5_02431 p4_2103 RUPResearch.KernelBase.u2149581322 a10739515432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515528 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515528) ((2,3),true) ((3,2),false) (good_php_transport p5_03421 p4_3102 RUPResearch.KernelBase.u2149581322 a10739515528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515912) ((2,3),true) ((3,2),false) (good_php_transport p5_14023 p4_0123 RUPResearch.KernelBase.u550293209602 a10739515912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739517448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739517448) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u550293209602 a10739517448 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739523592 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739523592) ((2,3),true) ((3,2),false) (good_php_transport p5_12403 p4_2013 RUPResearch.KernelBase.u550293209602 a10739523592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739548168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739548168) ((2,3),true) ((3,2),false) (good_php_transport p5_13402 p4_3012 RUPResearch.KernelBase.u550293209602 a10739548168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739646472 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739646472) ((2,3),true) ((3,2),false) (good_php_transport p5_24031 p4_0213 RUPResearch.KernelBase.u2149581322 a10739646472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10740039688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10740039688) ((2,3),true) ((3,2),false) (good_php_transport p5_20431 p4_1203 RUPResearch.KernelBase.u2149581322 a10740039688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10747904008 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10747904008) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_3201 RUPResearch.KernelBase.u2149581322 a10747904008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10773069832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10773069832) ((2,3),true) ((3,2),false) (good_php_transport p5_34021 p4_0312 RUPResearch.KernelBase.u2149581322 a10773069832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10873733128 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10873733128) ((2,3),true) ((3,2),false) (good_php_transport p5_30421 p4_1302 RUPResearch.KernelBase.u2149581322 a10873733128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a11276386312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11276386312) ((3,2),false) ((3,2),false) (good_php_transport p5_32401 p4_2301 RUPResearch.KernelBase.u2149581322 a11276386312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a45099253768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45099253768) ((4,1),false) ((4,1),false) (good_php_transport p5_40231 p4_1023 RUPResearch.KernelBase.u2149581322 a45099253768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a148178468872 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148178468872) ((2,3),true) ((3,2),false) (good_php_transport p5_42031 p4_2013 RUPResearch.KernelBase.u2149581322 a148178468872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a560495329288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560495329288) ((2,3),true) ((3,2),false) (good_php_transport p5_43021 p4_3012 RUPResearch.KernelBase.u2149581322 a560495329288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137581559810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581560322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581561858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581568002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581592578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581690882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137582084098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137583656962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137615114242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138118430722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a139729043458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a146171494402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a171941298178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a687337373698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r17 : RobS (insert first (PHP 5 4)) 1 (↑a137581559810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137581559810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137581559810 a137581559818 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559818) ((3,2),false) ((4,1),false) (good_php_transport p5_03421 p4_1023 RUPResearch.KernelBase.u2149581322 a137581559818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a137581559818 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559818) ((3,2),false) ((4,1),false) (good_php_transport p5_03421 p4_1023 RUPResearch.KernelBase.u2149581322 a137581559818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559842 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559842) ((3,2),false) ((4,1),false) (good_php_transport p5_04321 p4_2013 RUPResearch.KernelBase.u2149581322 a137581559842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559938 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559938) ((3,2),false) ((4,1),false) (good_php_transport p5_02341 p4_3012 RUPResearch.KernelBase.u2149581322 a137581559938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581560322 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581560322) ((3,2),false) ((4,1),false) (good_php_transport p5_01342 p4_0123 RUPResearch.KernelBase.u550293209602 a137581560322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581561858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581561858) ((3,2),false) ((4,1),false) (good_php_transport p5_13042 p4_1023 RUPResearch.KernelBase.u550293209602 a137581561858 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581568002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581568002) ((3,2),false) ((4,1),false) (good_php_transport p5_14032 p4_2013 RUPResearch.KernelBase.u550293209602 a137581568002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581592578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581592578) ((3,2),false) ((4,1),false) (good_php_transport p5_12034 p4_3012 RUPResearch.KernelBase.u550293209602 a137581592578 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581690882 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581690882) ((3,2),false) ((4,1),false) (good_php_transport p5_20341 p4_0312 RUPResearch.KernelBase.u2149581322 a137581690882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137582084098 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137582084098) ((3,2),false) ((4,1),false) (good_php_transport p5_23041 p4_1302 RUPResearch.KernelBase.u2149581322 a137582084098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137583656962 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137583656962) ((3,2),false) ((4,1),false) (good_php_transport p5_24031 p4_2301 RUPResearch.KernelBase.u2149581322 a137583656962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a137615114242 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137615114242) ((3,2),false) ((4,1),false) (good_php_transport p5_30421 p4_0123 RUPResearch.KernelBase.u2149581322 a137615114242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a138118430722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138118430722) ((3,2),false) ((3,2),false) (good_php_transport p5_34021 p4_2103 RUPResearch.KernelBase.u2149581322 a138118430722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a139729043458 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139729043458) ((3,2),false) ((4,1),false) (good_php_transport p5_32041 p4_3102 RUPResearch.KernelBase.u2149581322 a139729043458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a146171494402 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146171494402) ((3,2),false) ((4,1),false) (good_php_transport p5_40321 p4_0213 RUPResearch.KernelBase.u2149581322 a146171494402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a171941298178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171941298178) ((4,1),false) ((4,1),false) (good_php_transport p5_43021 p4_1203 RUPResearch.KernelBase.u2149581322 a171941298178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a687337373698 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687337373698) ((3,2),false) ((4,1),false) (good_php_transport p5_42031 p4_3201 RUPResearch.KernelBase.u2149581322 a687337373698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r18 : RobS (insert first (PHP 5 4)) 1 (↑a139586961410 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586961410 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586961410 a139586961418 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961418) ((2,3),true) ((3,2),false) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u2149581322 a139586961418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a139586961418 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961418) ((2,3),true) ((3,2),false) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u2149581322 a139586961418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961442 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961442) ((2,3),true) ((3,2),false) (good_php_transport p5_04231 p4_2013 RUPResearch.KernelBase.u2149581322 a139586961442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961538 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961538) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_3012 RUPResearch.KernelBase.u2149581322 a139586961538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961922 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961922) ((2,3),true) ((3,2),false) (good_php_transport p5_01243 p4_0123 RUPResearch.KernelBase.u550293209602 a139586961922 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586963458 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586963458) ((2,3),true) ((3,2),false) (good_php_transport p5_12043 p4_1023 RUPResearch.KernelBase.u550293209602 a139586963458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586969602 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586969602) ((2,3),true) ((3,2),false) (good_php_transport p5_14023 p4_2013 RUPResearch.KernelBase.u550293209602 a139586969602 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586994178 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586994178) ((2,3),true) ((3,2),false) (good_php_transport p5_13024 p4_3012 RUPResearch.KernelBase.u550293209602 a139586994178 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139587092482 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139587092482) ((2,3),true) ((3,2),false) (good_php_transport p5_20431 p4_0123 RUPResearch.KernelBase.u2149581322 a139587092482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a139589058562 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139589058562) ((2,3),true) ((3,2),false) (good_php_transport p5_24031 p4_2103 RUPResearch.KernelBase.u2149581322 a139589058562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139595350018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139595350018) ((3,2),false) ((4,1),false) (good_php_transport p5_23041 p4_3102 RUPResearch.KernelBase.u2149581322 a139595350018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139620515842 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620515842) ((2,3),true) ((3,2),false) (good_php_transport p5_30241 p4_0312 RUPResearch.KernelBase.u2149581322 a139620515842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139721179138 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139721179138) ((2,3),true) ((3,2),false) (good_php_transport p5_32041 p4_1302 RUPResearch.KernelBase.u2149581322 a139721179138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a140123832322 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123832322) ((3,2),false) ((3,2),false) (good_php_transport p5_34021 p4_2301 RUPResearch.KernelBase.u2149581322 a140123832322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a148176896002 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176896002) ((2,3),true) ((3,2),false) (good_php_transport p5_40231 p4_0213 RUPResearch.KernelBase.u2149581322 a148176896002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a173946699778 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946699778) ((4,1),false) ((4,1),false) (good_php_transport p5_42031 p4_1203 RUPResearch.KernelBase.u2149581322 a173946699778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a689342775298 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342775298) ((2,3),true) ((3,2),false) (good_php_transport p5_43021 p4_3201 RUPResearch.KernelBase.u2149581322 a689342775298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r19 : RobS (insert first (PHP 5 4)) 1 (↑a137472540680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137472540680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472540680 a137472540682 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540682) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2149581322 a137472540682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472540680 a137472540682 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540682) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2149581322 a137472540682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137472540712 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540712) ((2,3),true) ((3,2),false) (good_php_transport p5_04312 p4_2103 RUPResearch.KernelBase.u2149581322 a137472540712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540808 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540808) ((2,3),true) ((3,2),false) (good_php_transport p5_01342 p4_3102 RUPResearch.KernelBase.u2149581322 a137472540808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472541192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472541192) ((2,3),true) ((3,2),false) (good_php_transport p5_13042 p4_0312 RUPResearch.KernelBase.u2149581322 a137472541192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472542728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472542728) ((2,3),true) ((3,2),false) (good_php_transport p5_10342 p4_1302 RUPResearch.KernelBase.u2149581322 a137472542728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472548872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472548872) ((2,3),true) ((3,2),false) (good_php_transport p5_14302 p4_2301 RUPResearch.KernelBase.u2149581322 a137472548872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137472671752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472671752) ((2,3),true) ((3,2),false) (good_php_transport p5_23041 p4_0123 RUPResearch.KernelBase.u550293209602 a137472671752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137473064968 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473064968) ((2,3),true) ((3,2),false) (good_php_transport p5_02341 p4_1023 RUPResearch.KernelBase.u550293209602 a137473064968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137474637832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137474637832) ((2,3),true) ((3,2),false) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u550293209602 a137474637832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137480929288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480929288) ((3,2),false) ((4,1),false) (good_php_transport p5_12304 p4_3012 RUPResearch.KernelBase.u550293209602 a137480929288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137606758408 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606758408) ((2,3),true) ((3,2),false) (good_php_transport p5_30412 p4_1023 RUPResearch.KernelBase.u2149581322 a137606758408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a138009411592 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138009411592) ((3,2),false) ((3,2),false) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u2149581322 a138009411592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a139620024328 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620024328) ((2,3),true) ((3,2),false) (good_php_transport p5_31042 p4_3012 RUPResearch.KernelBase.u2149581322 a139620024328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a146062475272 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062475272) ((2,3),true) ((3,2),false) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u2149581322 a146062475272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a171832279048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171832279048) ((4,1),false) ((4,1),false) (good_php_transport p5_40312 p4_1203 RUPResearch.KernelBase.u2149581322 a171832279048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a687228354568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228354568) ((2,3),true) ((3,2),false) (good_php_transport p5_41302 p4_3201 RUPResearch.KernelBase.u2149581322 a687228354568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r20 : RobS (insert first (PHP 5 4)) 1 (↑a137573203970 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137573203970 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573203970 a137573203978 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573203978) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u2149581322 a137573203978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a137573203978 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573203978) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u2149581322 a137573203978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204002 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204002) ((2,3),true) ((3,2),false) (good_php_transport p5_04312 p4_2013 RUPResearch.KernelBase.u2149581322 a137573204002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204098 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204098) ((2,3),true) ((3,2),false) (good_php_transport p5_01342 p4_3012 RUPResearch.KernelBase.u2149581322 a137573204098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573204482 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573204482) ((2,3),true) ((3,2),false) (good_php_transport p5_10342 p4_0312 RUPResearch.KernelBase.u2149581322 a137573204482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573206018 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573206018) ((2,3),true) ((3,2),false) (good_php_transport p5_13042 p4_1302 RUPResearch.KernelBase.u2149581322 a137573206018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573212162 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573212162) ((2,3),true) ((3,2),false) (good_php_transport p5_14032 p4_2301 RUPResearch.KernelBase.u2149581322 a137573212162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a137573335042 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335042) ((2,3),true) ((3,2),false) (good_php_transport p5_02341 p4_0123 RUPResearch.KernelBase.u550293209602 a137573335042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573728258 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573728258) ((2,3),true) ((3,2),false) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u550293209602 a137573728258 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137575301122 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137575301122) ((2,3),true) ((3,2),false) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u550293209602 a137575301122 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137581592578 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581592578) ((3,2),false) ((4,1),false) (good_php_transport p5_12034 p4_3012 RUPResearch.KernelBase.u550293209602 a137581592578 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137606758402 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606758402) ((2,3),true) ((3,2),false) (good_php_transport p5_30412 p4_0123 RUPResearch.KernelBase.u2149581322 a137606758402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a138110074882 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110074882) ((3,2),false) ((3,2),false) (good_php_transport p5_34012 p4_2103 RUPResearch.KernelBase.u2149581322 a138110074882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a139720687618 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720687618) ((2,3),true) ((3,2),false) (good_php_transport p5_31042 p4_3102 RUPResearch.KernelBase.u2149581322 a139720687618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a146163138562 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163138562) ((2,3),true) ((3,2),false) (good_php_transport p5_40312 p4_0213 RUPResearch.KernelBase.u2149581322 a146163138562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a171932942338 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171932942338) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u2149581322 a171932942338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573203970 a137573203970 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573203970 a687329017858 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687329017858) ((2,3),true) ((3,2),false) (good_php_transport p5_41032 p4_3201 RUPResearch.KernelBase.u2149581322 a687329017858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r21 : RobS (insert first (PHP 5 4)) 1 (↑a34952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34952 a146601585050 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((3,2),false) ((3,2),false) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34952 a146601585050 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((3,2),false) ((3,2),false) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601581225 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((3,2),false) ((3,2),false) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601581225 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((3,2),false) ((3,2),false) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a146601585050 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((3,2),false) ((3,2),false) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34952 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34952 a166024 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a166024) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u2099722 a166024 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a559240 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a559240) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u133642 a559240 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a2132104 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2132104) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u2099722 a2132104 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a8423560 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8423560) ((3,2),false) ((4,1),false) (good_php_transport p5_01234 p4_3102 RUPResearch.KernelBase.u133642 a8423560 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a33589384 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33589384) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u2099722 a33589384 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a134252680 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134252680) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u133642 a134252680 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a536905864 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536905864) ((3,2),false) ((3,2),false) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u2099722 a536905864 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a2147518600 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147518600) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_3102 RUPResearch.KernelBase.u133642 a2147518600 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a8589969544 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589969544) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u2099722 a8589969544 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a34359773320 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359773320) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u133642 a34359773320 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a137438988424 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438988424) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u2099722 a137438988424 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34952 a549755848840 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755848840) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_3102 RUPResearch.KernelBase.u133642 a549755848840 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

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

theorem r22 : RobS (insert first (PHP 5 4)) 1 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10280 a560535349610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),false) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10280 a560535349610 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),false) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535333545 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),false) ((4,1),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a560535333545 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),false) ((4,1),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535349610 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),false) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a141352 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a141352) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u2099722 a141352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a534568 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a534568) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u133642 a534568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2107432 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2107432) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u133642 a2107432 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8398888 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8398888) ((3,2),false) ((4,1),false) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u2099722 a8398888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a33564712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33564712) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u2099722 a33564712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a134228008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134228008) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u133642 a134228008 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a536881192 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536881192) ((3,2),false) ((3,2),false) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u133642 a536881192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2147493928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147493928) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u2099722 a2147493928 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8589944872 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589944872) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u2099722 a8589944872 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a34359748648 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359748648) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u133642 a34359748648 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a137438963752 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438963752) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_2103 RUPResearch.KernelBase.u133642 a137438963752 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a549755824168 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755824168) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u2099722 a549755824168 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r23 : RobS (insert first (PHP 5 4)) 1 (↑a33410 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a33410 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33410 a172472444570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,2),false) ((3,2),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33410 a33410 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a172472444570 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,2),false) ((3,2),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a172472441510 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((3,2),false) ((3,2),false) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33410 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a33410 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a172472441510 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472441510) ((3,2),false) ((3,2),false) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472441510 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a172472444570 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((3,2),false) ((3,2),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33410 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33410 a164482 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a164482) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u133642 a164482 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a557698 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a557698) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u2099722 a557698 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a2130562 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2130562) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_0321 RUPResearch.KernelBase.u2099722 a2130562 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a8422018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8422018) ((3,2),false) ((4,1),false) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u133642 a8422018 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a33587842 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33587842) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u133642 a33587842 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a134251138 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134251138) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u2099722 a134251138 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a536904322 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536904322) ((3,2),false) ((3,2),false) (good_php_transport p5_01324 p4_0321 RUPResearch.KernelBase.u2099722 a536904322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a2147517058 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147517058) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u133642 a2147517058 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a8589968002 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589968002) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u133642 a8589968002 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a34359771778 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359771778) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u2099722 a34359771778 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a137438986882 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438986882) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_0321 RUPResearch.KernelBase.u2099722 a137438986882 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a33410 a549755847298 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755847298) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u133642 a549755847298 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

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

theorem r24 : RobS (insert first (PHP 5 4)) 1 (↑a2570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2570 a689889647210 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,2),false) ((3,2),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2570 a2570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a2570 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a689889647210 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,2),false) ((3,2),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a689889634970 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((3,2),false) ((3,2),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2570 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a2570 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a689889634970 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((3,2),false) ((3,2),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a689889647210 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,2),false) ((3,2),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a133642 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a133642) ((2,3),true) ((3,2),false) RUPResearch.KernelBase.good133642 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a526858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a526858) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u133642 a526858 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2099722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2099722) ((2,3),true) ((3,2),false) RUPResearch.KernelBase.good2099722 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a8391178 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8391178) ((3,2),false) ((4,1),false) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u2099722 a8391178 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a33557002 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33557002) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u133642 a33557002 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a134220298 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134220298) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u133642 a134220298 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a536873482 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536873482) ((3,2),false) ((3,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u2099722 a536873482 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2147486218 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147486218) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u2099722 a2147486218 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a8589937162 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589937162) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u133642 a8589937162 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a34359740938 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359740938) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u133642 a34359740938 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a137438956042 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438956042) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u2099722 a137438956042 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a549755816458 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755816458) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u2099722 a549755816458 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r25 : RobS (insert first (PHP 5 4)) 1 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789376520 a549789376522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((2,3),true) ((3,2),false) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789376520 a549789376522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((2,3),true) ((3,2),false) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789376552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376552) ((2,3),true) ((3,2),false) (good_php_transport p5_01342 p4_2103 RUPResearch.KernelBase.u2149581322 a549789376552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376648) ((2,3),true) ((3,2),false) (good_php_transport p5_04312 p4_3102 RUPResearch.KernelBase.u2149581322 a549789376648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789377032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789377032) ((2,3),true) ((3,2),false) (good_php_transport p5_13042 p4_0213 RUPResearch.KernelBase.u2149581322 a549789377032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789378568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789378568) ((2,3),true) ((3,2),false) (good_php_transport p5_10342 p4_1203 RUPResearch.KernelBase.u2149581322 a549789378568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789409288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789409288) ((2,3),true) ((3,2),false) (good_php_transport p5_14302 p4_3201 RUPResearch.KernelBase.u2149581322 a549789409288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789507592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789507592) ((2,3),true) ((3,2),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u550293209602 a549789507592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789900808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900808) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u550293209602 a549789900808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549791473672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791473672) ((2,3),true) ((3,2),false) (good_php_transport p5_12304 p4_2013 RUPResearch.KernelBase.u550293209602 a549791473672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549797765128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,2),false) ((4,1),false) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549923594248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923594248) ((2,3),true) ((3,2),false) (good_php_transport p5_30142 p4_1023 RUPResearch.KernelBase.u2149581322 a549923594248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a550326247432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326247432) ((3,2),false) ((3,2),false) (good_php_transport p5_31042 p4_2013 RUPResearch.KernelBase.u2149581322 a550326247432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a551936860168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551936860168) ((2,3),true) ((3,2),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u2149581322 a551936860168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a558379311112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379311112) ((2,3),true) ((3,2),false) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u2149581322 a558379311112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a584149114888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149114888) ((4,1),false) ((4,1),false) (good_php_transport p5_40312 p4_1302 RUPResearch.KernelBase.u2149581322 a584149114888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a687228329992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228329992) ((2,3),true) ((3,2),false) (good_php_transport p5_41302 p4_2301 RUPResearch.KernelBase.u2149581322 a687228329992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r26 : RobS (insert first (PHP 5 4)) 1 (↑a139586439170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586439170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586439170 a139586439178 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439178) ((2,3),true) ((3,2),false) (good_php_transport p5_01432 p4_1023 RUPResearch.KernelBase.u2149581322 a139586439178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a139586439178 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439178) ((2,3),true) ((3,2),false) (good_php_transport p5_01432 p4_1023 RUPResearch.KernelBase.u2149581322 a139586439178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439202 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439202) ((2,3),true) ((3,2),false) (good_php_transport p5_04132 p4_2013 RUPResearch.KernelBase.u2149581322 a139586439202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439298 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439298) ((2,3),true) ((3,2),false) (good_php_transport p5_03142 p4_3012 RUPResearch.KernelBase.u2149581322 a139586439298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586439682) ((2,3),true) ((3,2),false) (good_php_transport p5_10432 p4_0123 RUPResearch.KernelBase.u2149581322 a139586439682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a139586447362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586447362) ((2,3),true) ((3,2),false) (good_php_transport p5_14032 p4_2103 RUPResearch.KernelBase.u2149581322 a139586447362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586471938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586471938) ((2,3),true) ((3,2),false) (good_php_transport p5_13042 p4_3102 RUPResearch.KernelBase.u2149581322 a139586471938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586570242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586570242) ((2,3),true) ((3,2),false) (good_php_transport p5_02143 p4_0123 RUPResearch.KernelBase.u550293209602 a139586570242 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586963458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586963458) ((2,3),true) ((3,2),false) (good_php_transport p5_12043 p4_1023 RUPResearch.KernelBase.u550293209602 a139586963458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139588536322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588536322) ((2,3),true) ((3,2),false) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u550293209602 a139588536322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139594827778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594827778) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u550293209602 a139594827778 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139619993602 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139619993602) ((2,3),true) ((3,2),false) (good_php_transport p5_30142 p4_0312 RUPResearch.KernelBase.u2149581322 a139619993602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139720656898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720656898) ((2,3),true) ((3,2),false) (good_php_transport p5_31042 p4_1302 RUPResearch.KernelBase.u2149581322 a139720656898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a140123310082 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123310082) ((3,2),false) ((3,2),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u2149581322 a140123310082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a148176373762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176373762) ((2,3),true) ((3,2),false) (good_php_transport p5_40132 p4_0213 RUPResearch.KernelBase.u2149581322 a148176373762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a173946177538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946177538) ((4,1),false) ((4,1),false) (good_php_transport p5_41032 p4_1203 RUPResearch.KernelBase.u2149581322 a173946177538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586439170 a139586439170 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586439170 a689342253058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342253058) ((2,3),true) ((3,2),false) (good_php_transport p5_43012 p4_3201 RUPResearch.KernelBase.u2149581322 a689342253058 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r27 : RobS (insert first (PHP 5 4)) 1 (↑a35684360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a35684360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35684360 a35684362 (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684362) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2149581322 a35684362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35684360 a35684362 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684362) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2149581322 a35684362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a35684392 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684392) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_2103 RUPResearch.KernelBase.u2149581322 a35684392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684488 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684488) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_3102 RUPResearch.KernelBase.u2149581322 a35684488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684872 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684872) ((2,3),true) ((3,2),false) (good_php_transport p5_13024 p4_0312 RUPResearch.KernelBase.u2149581322 a35684872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35686408 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35686408) ((2,3),true) ((3,2),false) (good_php_transport p5_10324 p4_1302 RUPResearch.KernelBase.u2149581322 a35686408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35692552 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35692552) ((2,3),true) ((3,2),false) (good_php_transport p5_12304 p4_2301 RUPResearch.KernelBase.u2149581322 a35692552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a35815432 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35815432) ((2,3),true) ((3,2),false) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u2149581322 a35815432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a36208648 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36208648) ((2,3),true) ((3,2),false) (good_php_transport p5_20314 p4_1203 RUPResearch.KernelBase.u2149581322 a36208648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a44072968 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44072968) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_3201 RUPResearch.KernelBase.u2149581322 a44072968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a169902088 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a169902088) ((2,3),true) ((3,2),false) (good_php_transport p5_30214 p4_1023 RUPResearch.KernelBase.u2149581322 a169902088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a572555272 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572555272) ((3,2),false) ((3,2),false) (good_php_transport p5_32014 p4_2013 RUPResearch.KernelBase.u2149581322 a572555272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a2183168008 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183168008) ((2,3),true) ((3,2),false) (good_php_transport p5_31024 p4_3012 RUPResearch.KernelBase.u2149581322 a2183168008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a8625618952 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625618952) ((2,3),true) ((3,2),false) (good_php_transport p5_34021 p4_0123 RUPResearch.KernelBase.u550293209602 a8625618952 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a34395422728 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395422728) ((4,1),false) ((4,1),false) (good_php_transport p5_04321 p4_1023 RUPResearch.KernelBase.u550293209602 a34395422728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a137474637832 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137474637832) ((2,3),true) ((3,2),false) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u550293209602 a137474637832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a549791498248 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791498248) ((2,3),true) ((3,2),false) (good_php_transport p5_14302 p4_3012 RUPResearch.KernelBase.u550293209602 a549791498248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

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

def a10737557512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,0),false)}

def a36507361288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a551903436808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,3),false)}

theorem r28 : RobS (insert first (PHP 5 4)) 1 (↑a2147622920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2147622920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147622920 a2147622922 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622922) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2149581322 a2147622922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147622920 a2147622922 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622922) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2149581322 a2147622922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2147622952 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622952) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u2149581322 a2147622952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147623048 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147623048) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_3102 RUPResearch.KernelBase.u2149581322 a2147623048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147623432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147623432) ((2,3),true) ((3,2),false) (good_php_transport p5_12034 p4_0213 RUPResearch.KernelBase.u2149581322 a2147623432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147624968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147624968) ((2,3),true) ((3,2),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u2149581322 a2147624968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2147655688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147655688) ((2,3),true) ((3,2),false) (good_php_transport p5_13204 p4_3201 RUPResearch.KernelBase.u2149581322 a2147655688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2148147208 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2148147208) ((2,3),true) ((3,2),false) (good_php_transport p5_20134 p4_1023 RUPResearch.KernelBase.u2149581322 a2148147208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2149720072 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149720072) ((2,3),true) ((3,2),false) (good_php_transport p5_21034 p4_2013 RUPResearch.KernelBase.u2149581322 a2149720072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2156011528 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156011528) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u2149581322 a2156011528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2181177352 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181177352) ((2,3),true) ((3,2),false) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u2149581322 a2181177352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2281840648 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281840648) ((2,3),true) ((3,2),false) (good_php_transport p5_30214 p4_1302 RUPResearch.KernelBase.u2149581322 a2281840648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2684493832 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684493832) ((3,2),false) ((3,2),false) (good_php_transport p5_31204 p4_2301 RUPResearch.KernelBase.u2149581322 a2684493832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a10737557512 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737557512) ((2,3),true) ((3,2),false) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u550293209602 a10737557512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a36507361288 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507361288) ((4,1),false) ((4,1),false) (good_php_transport p5_04213 p4_1023 RUPResearch.KernelBase.u550293209602 a36507361288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a139586576392 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586576392) ((2,3),true) ((3,2),false) (good_php_transport p5_14203 p4_2013 RUPResearch.KernelBase.u550293209602 a139586576392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a551903436808 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551903436808) ((2,3),true) ((3,2),false) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u550293209602 a551903436808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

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

theorem r29 : RobS (insert first (PHP 5 4)) 1 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41951240 a41951242 (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,2),false) ((4,1),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41951240 a41951242 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,2),false) ((4,1),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951272 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951272) ((3,2),false) ((4,1),false) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u2149581322 a41951272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951368 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951368) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_3102 RUPResearch.KernelBase.u2149581322 a41951368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951752 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951752) ((3,2),false) ((4,1),false) (good_php_transport p5_13024 p4_0213 RUPResearch.KernelBase.u2149581322 a41951752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41953288 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41953288) ((3,2),false) ((4,1),false) (good_php_transport p5_10324 p4_1203 RUPResearch.KernelBase.u2149581322 a41953288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41984008 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41984008) ((3,2),false) ((4,1),false) (good_php_transport p5_12304 p4_3201 RUPResearch.KernelBase.u2149581322 a41984008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42082312 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42082312) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u2149581322 a42082312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42475528 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42475528) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_1302 RUPResearch.KernelBase.u2149581322 a42475528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a44048392 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44048392) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_2301 RUPResearch.KernelBase.u2149581322 a44048392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951240 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a176168968 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176168968) ((3,2),false) ((4,1),false) (good_php_transport p5_30124 p4_1023 RUPResearch.KernelBase.u2149581322 a176168968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a578822152 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578822152) ((3,2),false) ((3,2),false) (good_php_transport p5_31024 p4_2013 RUPResearch.KernelBase.u2149581322 a578822152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a2189434888 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189434888) ((3,2),false) ((4,1),false) (good_php_transport p5_32014 p4_3012 RUPResearch.KernelBase.u2149581322 a2189434888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a8631885832 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8631885832) ((3,2),false) ((4,1),false) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u550293209602 a8631885832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a34401689608 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401689608) ((4,1),false) ((4,1),false) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u550293209602 a34401689608 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a137480904712 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480904712) ((3,2),false) ((4,1),false) (good_php_transport p5_14302 p4_2013 RUPResearch.KernelBase.u550293209602 a137480904712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a549797765128 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,2),false) ((4,1),false) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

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

def a551905396738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,3),false)}

theorem r30 : RobS (insert first (PHP 5 4)) 1 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149582850 a2149582858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582858) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149582858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582858) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582882) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_2013 RUPResearch.KernelBase.u2149581322 a2149582882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582978) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_3012 RUPResearch.KernelBase.u2149581322 a2149582978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149583362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149583362) ((2,3),true) ((3,2),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u2149581322 a2149583362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149591042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149591042) ((2,3),true) ((3,2),false) (good_php_transport p5_12034 p4_2103 RUPResearch.KernelBase.u2149581322 a2149591042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149615618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149615618) ((2,3),true) ((3,2),false) (good_php_transport p5_13024 p4_3102 RUPResearch.KernelBase.u2149581322 a2149615618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149713922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149713922) ((2,3),true) ((3,2),false) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u2149581322 a2149713922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2150107138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2150107138) ((2,3),true) ((3,2),false) (good_php_transport p5_21034 p4_1203 RUPResearch.KernelBase.u2149581322 a2150107138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2157971458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2157971458) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_3201 RUPResearch.KernelBase.u2149581322 a2157971458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2183137282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183137282) ((2,3),true) ((3,2),false) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u2149581322 a2183137282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2283800578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2283800578) ((2,3),true) ((3,2),false) (good_php_transport p5_31024 p4_1302 RUPResearch.KernelBase.u2149581322 a2283800578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2686453762 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2686453762) ((3,2),false) ((3,2),false) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u2149581322 a2686453762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a10739517442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739517442) ((2,3),true) ((3,2),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u550293209602 a10739517442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a36509321218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509321218) ((4,1),false) ((4,1),false) (good_php_transport p5_14023 p4_1023 RUPResearch.KernelBase.u550293209602 a36509321218 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a139588536322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588536322) ((2,3),true) ((3,2),false) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u550293209602 a139588536322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a551905396738 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551905396738) ((2,3),true) ((3,2),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a8592064520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592065032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592066568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592072712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592195592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592588808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,2),false),((4,0),false)}

def a8600453128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((2,3),false),((4,0),false)}

def a8726282248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a9128935432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,2),false),((4,0),false)}

def a42951802888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,1),false)}

def a146031017992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,2),false)}

def a558347878408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,3),false)}

theorem r31 : RobS (insert first (PHP 5 4)) 1 (↑a8592064520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8592064520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592064520 a8592064522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064522) ((2,3),true) ((3,2),false) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u2149581322 a8592064522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592064520 a8592064522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064522) ((2,3),true) ((3,2),false) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u2149581322 a8592064522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8592064552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064552) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_2103 RUPResearch.KernelBase.u2149581322 a8592064552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064648) ((2,3),true) ((3,2),false) (good_php_transport p5_01423 p4_3102 RUPResearch.KernelBase.u2149581322 a8592064648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592065032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592065032) ((2,3),true) ((3,2),false) (good_php_transport p5_14023 p4_0312 RUPResearch.KernelBase.u2149581322 a8592065032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592066568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592066568) ((2,3),true) ((3,2),false) (good_php_transport p5_10423 p4_1302 RUPResearch.KernelBase.u2149581322 a8592066568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592072712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592072712) ((2,3),true) ((3,2),false) (good_php_transport p5_12403 p4_2301 RUPResearch.KernelBase.u2149581322 a8592072712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8592195592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592195592) ((2,3),true) ((3,2),false) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u2149581322 a8592195592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592588808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592588808) ((2,3),true) ((3,2),false) (good_php_transport p5_20413 p4_1203 RUPResearch.KernelBase.u2149581322 a8592588808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8600453128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8600453128) ((3,2),false) ((4,1),false) (good_php_transport p5_21403 p4_3201 RUPResearch.KernelBase.u2149581322 a8600453128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8625618952 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625618952) ((2,3),true) ((3,2),false) (good_php_transport p5_34021 p4_0123 RUPResearch.KernelBase.u550293209602 a8625618952 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8726282248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726282248) ((2,3),true) ((3,2),false) (good_php_transport p5_03421 p4_1023 RUPResearch.KernelBase.u550293209602 a8726282248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a9128935432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9128935432) ((3,2),false) ((3,2),false) (good_php_transport p5_23401 p4_2013 RUPResearch.KernelBase.u550293209602 a9128935432 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a10739548168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739548168) ((2,3),true) ((3,2),false) (good_php_transport p5_13402 p4_3012 RUPResearch.KernelBase.u550293209602 a10739548168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a42951802888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42951802888) ((4,1),false) ((4,1),false) (good_php_transport p5_40213 p4_1023 RUPResearch.KernelBase.u2149581322 a42951802888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a146031017992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031017992) ((2,3),true) ((3,2),false) (good_php_transport p5_42013 p4_2013 RUPResearch.KernelBase.u2149581322 a146031017992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a558347878408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347878408) ((2,3),true) ((3,2),false) (good_php_transport p5_41023 p4_3012 RUPResearch.KernelBase.u2149581322 a558347878408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

#print axioms r31

end RUPResearch.KernelDominance8
