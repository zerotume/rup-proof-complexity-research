import KernelLearned1Node10

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r88 : RobS (insert first (PHP 5 4)) 1 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149582850 a2149582858 (by decide +kernel) (good_php_insert_small (C := first) (U := a2149582858) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149582858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2149582858) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2149582882) (good_php_transport p5_02134 p4_2013 RUPResearch.KernelBase.u2149581322 a2149582882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2149582978) (good_php_transport p5_03124 p4_3012 RUPResearch.KernelBase.u2149581322 a2149582978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149583362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2149583362) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u2149581322 a2149583362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149591042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2149591042) (good_php_transport p5_12034 p4_2103 RUPResearch.KernelBase.u2149581322 a2149591042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149615618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2149615618) (good_php_transport p5_13024 p4_3102 RUPResearch.KernelBase.u2149581322 a2149615618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149713922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2149713922) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u2149581322 a2149713922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2150107138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2150107138) (good_php_transport p5_21034 p4_1203 RUPResearch.KernelBase.u2149581322 a2150107138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2157971458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2157971458) (good_php_transport p5_23014 p4_3201 RUPResearch.KernelBase.u2149581322 a2157971458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2183137282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2183137282) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u2149581322 a2183137282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2283800578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2283800578) (good_php_transport p5_31024 p4_1302 RUPResearch.KernelBase.u2149581322 a2283800578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2686453762 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a2686453762) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u2149581322 a2686453762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a10739517442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a10739517442) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u550293209602 a10739517442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a36509321218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a36509321218) (good_php_transport p5_14023 p4_1023 RUPResearch.KernelBase.u550293209602 a36509321218 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a139588536322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a139588536322) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u550293209602 a139588536322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a551905396738 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a551905396738) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

theorem r89 : RobS (insert first (PHP 5 4)) 2 (↑a42949672968 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672968) (by decide +kernel) (transport p5_40123 p4_1023 a522 a42949672968 (by decide +kernel) RUPResearch.KernelBase.r30)

theorem r90 : RobS (insert first (PHP 5 4)) 2 (↑a42949672962 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672962) (by decide +kernel) (transport p5_40123 p4_0123 a522 a42949672962 (by decide +kernel) RUPResearch.KernelBase.r30)

theorem r91 : RobS (insert first (PHP 5 4)) 2 (↑a146028888072 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a146028888072) (by decide +kernel) (transport p5_40123 p4_0213 a8202 a146028888072 (by decide +kernel) RUPResearch.KernelBase.r31)

theorem r92 : RobS (insert first (PHP 5 4)) 2 (↑a34359738408 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738408) (by decide +kernel) (transport p5_04123 p4_1203 a522 a34359738408 (by decide +kernel) RUPResearch.KernelBase.r30)

theorem r93 : RobS (insert first (PHP 5 4)) 2 (↑a549755813928 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,3),false)) (by decide +kernel) 2 (↑a549755813928) (by decide +kernel) (transport p5_04123 p4_1230 a8202 a549755813928 (by decide +kernel) RUPResearch.KernelBase.r31)

theorem r94 : RobS (insert first (PHP 5 4)) 2 (↑a34359738378 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738378) (by decide +kernel) (transport p5_04123 p4_1023 a522 a34359738378 (by decide +kernel) RUPResearch.KernelBase.r30)

theorem r95 : RobS (insert first (PHP 5 4)) 2 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934602 a560501653610 (by decide +kernel) r78)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a560501653610 ((0,2),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a8589934602 a146567864474 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a560501653610 a146567864474 (by decide +kernel) (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a8589934602 a8589935114 ((1,0),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a8589934602 a8589936650 ((1,1),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a8589934602 a8589942794 ((1,2),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a8589934602 a8589967370 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8589942794 a8589967370 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589934602 a8590065674 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589935114 a8590065674 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8589934602 a8590458890 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589936650 a8590458890 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a8589934602 a8592031754 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589942794 a8592031754 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589934602 a8598323210 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a8589942794 a8598323210 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589934602 a8623489034 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589935114 a8623489034 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8589934602 a8724152330 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589936650 a8724152330 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a8589934602 a9126805514 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589942794 a9126805514 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589934602 a10737418250 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0132 first a8589942794 a10737418250 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a42949672970 ((4,1),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a8589934602 a146028888074 ((4,2),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a8589934602 a558345748490 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a146028888074 a558345748490 (by decide +kernel) (by decide +kernel) r2))

#print axioms r95

end RUPResearch.KernelLearned1
