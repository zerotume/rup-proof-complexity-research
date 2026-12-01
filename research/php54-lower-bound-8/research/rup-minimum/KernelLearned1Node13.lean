import KernelLearned1Node12

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r104 : RobS (insert first (PHP 5 4)) 2 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,3),false)) (by decide +kernel) 2 (↑a549755822088) (by decide +kernel) (transport p5_01423 p4_1230 a2099202 a549755822088 (by decide +kernel) RUPResearch.KernelBase.r34)

theorem r105 : RobS (insert first (PHP 5 4)) 2 (↑a34359740418 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359740418) (by decide +kernel) (transport p5_14023 p4_1023 a524802 a34359740418 (by decide +kernel) RUPResearch.KernelBase.r33)

theorem r106 : RobS (insert first (PHP 5 4)) 2 (↑a8589936642 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589936642 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589936642 a8589936650 (by decide +kernel) r16)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589936642 a8589936642 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936642 a8589936650 ((0,1),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a8589936642 a8589936674 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589942794 a8589936674 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589936642 a8589936770 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8589942794 a8589936770 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589936642 a8589937154 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589935114 a8589937154 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8589936642 a8589936642 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936642 a8589944834 ((1,2),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a8589936642 a8589969410 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8589944834 a8589969410 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a8589936642 a8590067714 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8590459394 a8590067714 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589936642 a8590460930 ((2,1),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a8589936642 a8592033794 ((2,2),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a8589936642 a8598325250 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8592033794 a8598325250 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a8589936642 a8623491074 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8590459394 a8623491074 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589936642 a8724154370 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8590460930 a8724154370 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a8589936642 a9126807554 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8592033794 a9126807554 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a8589936642 a10737420290 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8592033794 a10737420290 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a8589936642 a8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589936642 a42949675010 ((4,1),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a8589936642 a146028890114 ((4,2),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a8589936642 a558345750530 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a146028890114 a558345750530 (by decide +kernel) (by decide +kernel) r9))

theorem r107 : RobS (insert first (PHP 5 4)) 2 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589942792 a8589942794 (by decide +kernel) r27)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589942792 a8589942794 ((0,0),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589942824 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589936680 a8589942824 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589942792 a8589942920 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8589967400 a8589942920 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a8589942792 a8589943304 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8589942794 a8589943304 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589942792 a8589944840 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589936680 a8589944840 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589975560 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0231 first a8589967400 a8589975560 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a8589942792 a8590073864 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8592033794 a8590073864 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a8589942792 a8590467080 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8592033800 a8590467080 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589942792 a8592039944 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_12034 p4_0213 first a8592033800 a8592039944 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589942792 a8598331400 ((2,3),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a8589942792 a8623497224 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a8592033794 a8623497224 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a8589942792 a8724160520 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8592033800 a8724160520 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589942792 a9126813704 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_13024 p4_0213 first a8592033800 a9126813704 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589942792 a10737426440 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8598331400 a10737426440 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a42949681160 ((4,1),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a8589942792 a146028896264 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a42949681160 a146028896264 (by decide +kernel) (by decide +kernel) r8))
  · exact Or.inl (branch_weaken a8589942792 a558345756680 ((4,3),false) (by decide +kernel) (by decide +kernel) r10)

theorem r108 : RobS (insert first (PHP 5 4)) 2 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137438955522) (by decide +kernel) (transport p5_01423 p4_0123 a2099202 a137438955522 (by decide +kernel) RUPResearch.KernelBase.r34)

theorem r109 : RobS (insert first (PHP 5 4)) 2 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2088 a551911721066 (by decide +kernel) r85)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2088 a551911721066 ((0,0),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a8623622825 ((0,3),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a2088 a2600 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10250 a2600 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a2088 a2088 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a10280 ((1,2),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a2088 a34856 ((1,3),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a2088 a133160 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a534530 a133160 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a2088 a526376 ((2,1),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a2088 a2099240 ((2,2),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a2088 a8390696 ((2,3),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a2088 a33556520 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a534530 a33556520 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a2088 a134219816 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a526376 a134219816 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a2088 a536873000 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a2099240 a536873000 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a2088 a2147485736 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8390696 a2147485736 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a2088 a8589936680 ((4,0),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a2088 a34359740456 ((4,1),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a2088 a137438955560 ((4,2),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a2088 a549755815976 ((4,3),false) (by decide +kernel) (by decide +kernel) r13)

theorem r110 : RobS (insert first (PHP 5 4)) 2 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2058 a551911721066 (by decide +kernel) r85)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2058 a2058 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a2058 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a551911721066 ((0,2),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a2058 a137977931930 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a2058 a2570 ((1,0),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a2058 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a10250 ((1,2),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a2058 a34826 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a10250 a34826 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a2058 a133130 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a524810 a133130 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a2058 a526346 ((2,1),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a2058 a2099210 ((2,2),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a2058 a8390666 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2099210 a8390666 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a2058 a33556490 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a524810 a33556490 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a2058 a134219786 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a526346 a134219786 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a2058 a536872970 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a2099210 a536872970 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a2058 a2147485706 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2099210 a2147485706 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a2058 a8589936650 ((4,0),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a2058 a34359740426 ((4,1),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a2058 a137438955530 ((4,2),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a2058 a549755815946 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137438955530 a549755815946 (by decide +kernel) (by decide +kernel) r19))

theorem r111 : RobS (insert first (PHP 5 4)) 2 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a522 a551911719530 (by decide +kernel) r86)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a522 a522 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a522 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a522 a137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719530 a137977930394 (by decide +kernel) (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a522 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a2570 ((1,1),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a522 a8714 ((1,2),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a522 a33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8714 a33290 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a522 a131594 ((2,0),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a522 a524810 ((2,1),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a522 a2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a522 a8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2097674 a8389130 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a522 a33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a131594 a33554954 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a522 a134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a524810 a134218250 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a522 a536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a2097674 a536871434 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a522 a2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2097674 a2147484170 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a522 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a522 a34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a522 a137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a522 a549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137438953994 a549755814410 (by decide +kernel) (by decide +kernel) r20))

#print axioms r111

end RUPResearch.KernelLearned1
