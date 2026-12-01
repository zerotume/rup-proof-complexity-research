import KernelLearned1Node0

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r8 : RobS (insert first (PHP 5 4)) 1 (↑a42949681160 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949681160) (by decide +kernel) (transport p5_40123 p4_1023 a2097674 a42949681160 (by decide +kernel) RUPResearch.KernelBase.r16)

theorem r9 : RobS (insert first (PHP 5 4)) 1 (↑a146028890114 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146028890114) (by decide +kernel) (transport p5_40123 p4_0213 a2097674 a146028890114 (by decide +kernel) RUPResearch.KernelBase.r16)

theorem r10 : RobS (insert first (PHP 5 4)) 1 (↑a558345756680 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,3),false)) (by decide +kernel) 1 (↑a558345756680) (by decide +kernel) (transport p5_40123 p4_0312 a8396810 a558345756680 (by decide +kernel) RUPResearch.KernelBase.r17)

theorem r11 : RobS (insert first (PHP 5 4)) 1 (↑a34359740456 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740456) (by decide +kernel) (transport p5_01423 p4_1203 a131594 a34359740456 (by decide +kernel) RUPResearch.KernelBase.r12)

theorem r12 : RobS (insert first (PHP 5 4)) 1 (↑a137438955560 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438955560) (by decide +kernel) (transport p5_01423 p4_1203 a524810 a137438955560 (by decide +kernel) RUPResearch.KernelBase.r14)

theorem r13 : RobS (insert first (PHP 5 4)) 1 (↑a549755815976 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,3),false)) (by decide +kernel) 1 (↑a549755815976) (by decide +kernel) (transport p5_01423 p4_1230 a2097674 a549755815976 (by decide +kernel) RUPResearch.KernelBase.r16)

theorem r14 : RobS (insert first (PHP 5 4)) 1 (↑a34359740426 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740426) (by decide +kernel) (transport p5_01423 p4_1023 a131594 a34359740426 (by decide +kernel) RUPResearch.KernelBase.r12)

theorem r15 : RobS (insert first (PHP 5 4)) 1 (↑a8589935114 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8589935114 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589935114 a560501654122 (by decide +kernel) (good_php_insert_small (C := first) (U := a560501654122) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589935114 a8589935114 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589935114 a8589935114 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589935114 a560501654122 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a560501654122) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a146567864986 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a146567864986) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8589935114 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589935114 a8589937162 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589937162) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u133642 a8589937162 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8589943306 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589943306) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u139786 a8589943306 (by decide +kernel) RUPResearch.KernelBase.good139786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8589967882 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8589967882) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u139786 a8589967882 (by decide +kernel) RUPResearch.KernelBase.good139786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8590066186 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590066186) (good_php_transport p5_01243 p4_0123 RUPResearch.KernelBase.u33686026 a8590066186 (by decide +kernel) RUPResearch.KernelBase.good33686026) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8590459402 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590459402) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u134349322 a8590459402 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8592032266 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8592032266) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u537002506 a8592032266 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8598323722 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8598323722) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u537002506 a8598323722 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8623489546 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8623489546) (good_php_transport p5_01342 p4_0123 RUPResearch.KernelBase.u33686026 a8623489546 (by decide +kernel) RUPResearch.KernelBase.good33686026) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8724152842 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8724152842) (good_php_transport p5_01432 p4_0123 RUPResearch.KernelBase.u134349322 a8724152842 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a9126806026 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a9126806026) (good_php_transport p5_01432 p4_0123 RUPResearch.KernelBase.u537002506 a9126806026 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a10737418762 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a10737418762) (good_php_transport p5_01432 p4_0132 RUPResearch.KernelBase.u537002506 a10737418762 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589935114 a42949673482 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a42949673482) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u133642 a42949673482 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a146028888586 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a146028888586) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u139786 a146028888586 (by decide +kernel) RUPResearch.KernelBase.good139786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8589935114 a558345749002 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a558345749002) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u139786 a558345749002 (by decide +kernel) RUPResearch.KernelBase.good139786) (by decide +kernel)))

#print axioms r15

end RUPResearch.KernelLearned1
