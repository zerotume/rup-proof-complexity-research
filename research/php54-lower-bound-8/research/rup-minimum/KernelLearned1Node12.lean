import KernelLearned1Node11

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r96 : RobS (insert first (PHP 5 4)) 2 (↑a8589934632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934632 a560501653610 (by decide +kernel) r78)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934632 a560501653610 ((0,0),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a8589934632 a8589934632 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934632 a8589934632 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934632 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a8589934632 a8589935144 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589944834 a8589935144 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a8589934632 a8589936680 ((1,1),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a8589934632 a8589942824 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589936680 a8589942824 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589934632 a8589967400 ((1,3),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a8589934632 a8590065704 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8589944834 a8590065704 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a8589934632 a8590458920 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589936680 a8590458920 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589934632 a8592031784 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a8589936680 a8592031784 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589934632 a8598323240 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589967400 a8598323240 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a8589934632 a8623489064 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a8589944834 a8623489064 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a8589934632 a8724152360 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589936680 a8724152360 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589934632 a9126805544 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0213 first a8589936680 a9126805544 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589934632 a10737418280 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589967400 a10737418280 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a8589934632 a8589934632 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934632 a42949673000 ((4,1),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a8589934632 a146028888104 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a42949673000 a146028888104 (by decide +kernel) (by decide +kernel) r1))
  · exact Or.inl (branch_weaken a8589934632 a558345748520 ((4,3),false) (by decide +kernel) (by decide +kernel) r3)

theorem r97 : RobS (insert first (PHP 5 4)) 2 (↑a137438953482 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137438953482) (by decide +kernel) (transport p5_04123 p4_0123 a8202 a137438953482 (by decide +kernel) RUPResearch.KernelBase.r31)

theorem r98 : RobS (insert first (PHP 5 4)) 2 (↑a34359740424 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359740424) (by decide +kernel) (transport p5_01423 p4_1023 a131586 a34359740424 (by decide +kernel) RUPResearch.KernelBase.r32)

theorem r99 : RobS (insert first (PHP 5 4)) 2 (↑a137438955528 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137438955528) (by decide +kernel) (transport p5_01423 p4_1203 a524802 a137438955528 (by decide +kernel) RUPResearch.KernelBase.r33)

theorem r100 : RobS (insert first (PHP 5 4)) 2 (↑a8589935106 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589935106 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589935106 a8589935114 (by decide +kernel) r15)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589935106 a8589935106 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589935106 a8589935114 ((0,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a8589935106 a8589935138 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589935114 a8589935138 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8589935106 a8589935234 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8589935114 a8589935234 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8589935106 a8589935106 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589935106 a8589937154 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589935114 a8589937154 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8589935106 a8589943298 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8589935114 a8589943298 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8589935106 a8589967874 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a8589935114 a8589967874 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8589935106 a8590066178 ((2,0),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a8589935106 a8590459394 ((2,1),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a8589935106 a8592032258 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8590459394 a8592032258 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589935106 a8598323714 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8590459394 a8598323714 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589935106 a8623489538 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8590066178 a8623489538 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a8589935106 a8724152834 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8590459394 a8724152834 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589935106 a9126806018 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0213 first a8590459394 a9126806018 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589935106 a10737418754 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0312 first a8590459394 a10737418754 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589935106 a8589935106 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589935106 a42949673474 ((4,1),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a8589935106 a146028888578 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a42949673474 a146028888578 (by decide +kernel) (by decide +kernel) r5))
  · exact Or.inl (branch_weaken a8589935106 a558345748994 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a42949673474 a558345748994 (by decide +kernel) (by decide +kernel) r5))

theorem r101 : RobS (insert first (PHP 5 4)) 2 (↑a8589936648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589936648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589936648 a8589936650 (by decide +kernel) r16)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589936648 a8589936650 ((0,0),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a8589936648 a8589936648 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936648 a8589936680 ((0,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a8589936648 a8589936776 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8589936680 a8589936776 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589936648 a8589937160 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589936650 a8589937160 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a8589936648 a8589936648 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936648 a8589944840 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589936680 a8589944840 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589936648 a8589969416 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0132 first a8589936680 a8589969416 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589936648 a8590067720 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8590460930 a8590067720 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a8589936648 a8590460936 ((2,1),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a8589936648 a8592033800 ((2,2),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a8589936648 a8598325256 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8592033800 a8598325256 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589936648 a8623491080 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a8590460930 a8623491080 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a8589936648 a8724154376 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8590460936 a8724154376 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a8589936648 a9126807560 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8592033800 a9126807560 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589936648 a10737420296 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8592033800 a10737420296 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589936648 a8589936648 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936648 a42949675016 ((4,1),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a8589936648 a146028890120 ((4,2),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a8589936648 a558345750536 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a146028890120 a558345750536 (by decide +kernel) (by decide +kernel) r6))

theorem r102 : RobS (insert first (PHP 5 4)) 2 (↑a34359738882 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738882) (by decide +kernel) (transport p5_01423 p4_0123 a524802 a34359738882 (by decide +kernel) RUPResearch.KernelBase.r33)

theorem r103 : RobS (insert first (PHP 5 4)) 2 (↑a34359746568 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359746568) (by decide +kernel) (transport p5_04123 p4_1203 a524802 a34359746568 (by decide +kernel) RUPResearch.KernelBase.r33)

#print axioms r103

end RUPResearch.KernelLearned1
