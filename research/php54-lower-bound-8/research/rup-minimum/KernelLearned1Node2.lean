import KernelLearned1Node1

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r16 : RobS (insert first (PHP 5 4)) 1 (↑a8589936650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8589936650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589936650 a560501655658 (by decide +kernel) (good_php_insert_small (C := first) (U := a560501655658) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589936650 a8589936650 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936650 a8589936650 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936650 a560501655658 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a560501655658) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a146567866522 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a146567866522) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u551912243818 a146567866522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8589937162 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589937162) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u133642 a8589937162 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8589936650 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936650 a8589944842 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589944842) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u533002 a8589944842 (by decide +kernel) RUPResearch.KernelBase.good533002) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8589969418 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589969418) (good_php_transport p5_01423 p4_1032 RUPResearch.KernelBase.u533002 a8589969418 (by decide +kernel) RUPResearch.KernelBase.good533002) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8590067722 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590067722) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u134349322 a8590067722 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8590460938 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590460938) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u134349322 a8590460938 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8592033802 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8592033802) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u537395722 a8592033802 (by decide +kernel) RUPResearch.KernelBase.good537395722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8598325258 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8598325258) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u537395722 a8598325258 (by decide +kernel) RUPResearch.KernelBase.good537395722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8623491082 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8623491082) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u134349322 a8623491082 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8724154378 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8724154378) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u134349322 a8724154378 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a9126807562 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a9126807562) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u537395722 a9126807562 (by decide +kernel) RUPResearch.KernelBase.good537395722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a10737420298 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a10737420298) (good_php_transport p5_04132 p4_0132 RUPResearch.KernelBase.u537395722 a10737420298 (by decide +kernel) RUPResearch.KernelBase.good537395722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a8589936650 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936650 a42949675018 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a42949675018) (good_php_transport p5_04123 p4_1023 RUPResearch.KernelBase.u133642 a42949675018 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a146028890122 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a146028890122) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u533002 a146028890122 (by decide +kernel) RUPResearch.KernelBase.good533002) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936650 a558345750538 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a558345750538) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u533002 a558345750538 (by decide +kernel) RUPResearch.KernelBase.good533002) (by decide +kernel)))

theorem r17 : RobS (insert first (PHP 5 4)) 1 (↑a34359738890 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359738890) (by decide +kernel) (transport p5_01423 p4_0123 a524810 a34359738890 (by decide +kernel) RUPResearch.KernelBase.r14)

theorem r18 : RobS (insert first (PHP 5 4)) 1 (↑a8589936680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8589936680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589936680 a560501655658 (by decide +kernel) (good_php_insert_small (C := first) (U := a560501655658) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589936680 a560501655658 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a560501655658) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8589936680 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936680 a8589936680 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936680 a8623622825 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8623622825) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911719530 a8623622825 (by decide +kernel) RUPResearch.KernelBase.good551911719530) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8589937192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589937192) (good_php_transport p5_10423 p4_1023 RUPResearch.KernelBase.u533002 a8589937192 (by decide +kernel) RUPResearch.KernelBase.good533002) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8589936680 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936680 a8589944872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589944872) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u2099722 a8589944872 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8589969448 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589969448) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u8397322 a8589969448 (by decide +kernel) RUPResearch.KernelBase.good8397322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8590067752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590067752) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u35659786 a8590067752 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8590460968 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590460968) (good_php_transport p5_01243 p4_1203 RUPResearch.KernelBase.u537002506 a8590460968 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8592033832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8592033832) (good_php_transport p5_01243 p4_1203 RUPResearch.KernelBase.u537395722 a8592033832 (by decide +kernel) RUPResearch.KernelBase.good537395722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8598325288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8598325288) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u2149581322 a8598325288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8623491112 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8623491112) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u35659786 a8623491112 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8724154408 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8724154408) (good_php_transport p5_01342 p4_1203 RUPResearch.KernelBase.u537002506 a8724154408 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a9126807592 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a9126807592) (good_php_transport p5_01342 p4_1203 RUPResearch.KernelBase.u537395722 a9126807592 (by decide +kernel) RUPResearch.KernelBase.good537395722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a10737420328 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a10737420328) (good_php_transport p5_01432 p4_1203 RUPResearch.KernelBase.u2149581322 a10737420328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a8589936680 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936680 a42949675048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a42949675048) (good_php_transport p5_40123 p4_1023 RUPResearch.KernelBase.u139786 a42949675048 (by decide +kernel) RUPResearch.KernelBase.good139786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a146028890152 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a146028890152) (good_php_transport p5_04123 p4_2103 RUPResearch.KernelBase.u533002 a146028890152 (by decide +kernel) RUPResearch.KernelBase.good533002) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589936680 a558345750568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a558345750568) (good_php_transport p5_04123 p4_1203 RUPResearch.KernelBase.u172042 a558345750568 (by decide +kernel) RUPResearch.KernelBase.good172042) (by decide +kernel)))

theorem r19 : RobS (insert first (PHP 5 4)) 1 (↑a137438955530 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438955530) (by decide +kernel) (transport p5_01423 p4_1023 a2097674 a137438955530 (by decide +kernel) RUPResearch.KernelBase.r16)

theorem r20 : RobS (insert first (PHP 5 4)) 1 (↑a137438953994 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438953994) (by decide +kernel) (transport p5_01423 p4_0123 a2097674 a137438953994 (by decide +kernel) RUPResearch.KernelBase.r16)

theorem r21 : RobS (insert first (PHP 5 4)) 1 (↑a549755846696 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,3),false)) (by decide +kernel) 1 (↑a549755846696) (by decide +kernel) (transport p5_01423 p4_1230 a2105354 a549755846696 (by decide +kernel) RUPResearch.KernelBase.r13)

theorem r22 : RobS (insert first (PHP 5 4)) 1 (↑a137438961674 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438961674) (by decide +kernel) (transport p5_01423 p4_0123 a2105354 a137438961674 (by decide +kernel) RUPResearch.KernelBase.r13)

theorem r23 : RobS (insert first (PHP 5 4)) 1 (↑a34359771176 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771176) (by decide +kernel) (transport p5_04123 p4_1230 a2097674 a34359771176 (by decide +kernel) RUPResearch.KernelBase.r16)

#print axioms r23

end RUPResearch.KernelLearned1
