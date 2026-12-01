import KernelLearned1Node16

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r136 : RobS (insert first (PHP 5 4)) 4 (↑a34359738368 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 4 (↑a34359738368) (by decide +kernel) (transport p5_40123 p4_1023 a2 a34359738368 (by decide +kernel) RUPResearch.KernelBase.r42)

theorem r137 : RobS (insert first (PHP 5 4)) 4 (↑a8589934592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8589934592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934592 a8589934594 (by decide +kernel) r127)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934592 a8589934594 ((0,0),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a8589934592 a8589934600 ((0,1),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a8589934592 a8589934624 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589934600 a8589934624 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8589934720 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8589934600 a8589934720 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8589935104 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934594 a8589935104 (by decide +kernel) (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a8589934592 a8589936640 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934600 a8589936640 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8589942784 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8589934600 a8589942784 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8589967360 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a8589934600 a8589967360 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8590065664 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8589934594 a8590065664 (by decide +kernel) (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a8589934592 a8590458880 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8589934600 a8590458880 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8592031744 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8589934600 a8592031744 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8598323200 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a8589934600 a8598323200 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8623489024 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a8589934594 a8623489024 (by decide +kernel) (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a8589934592 a8724152320 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a8589934600 a8724152320 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a9126805504 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0213 first a8589934600 a9126805504 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a10737418240 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0312 first a8589934600 a10737418240 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8589934592 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934592 a42949672960 ((4,1),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a8589934592 a146028888064 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a42949672960 a146028888064 (by decide +kernel) (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a8589934592 a558345748480 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a42949672960 a558345748480 (by decide +kernel) (by decide +kernel) r124))

theorem r138 : RobS (insert first (PHP 5 4)) 4 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8 a10 (by decide +kernel) r131)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8 a10 ((0,0),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a8 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8 a40 ((0,2),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a8 a136 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a40 a136 (by decide +kernel) (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8 a520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2050 a520 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a8 a2056 ((1,1),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a8 a8200 ((1,2),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a8 a32776 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8200 a32776 (by decide +kernel) (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8 a131080 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2050 a131080 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a8 a524296 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2056 a524296 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a8 a2097160 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8200 a2097160 (by decide +kernel) (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8 a8388616 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a8200 a8388616 (by decide +kernel) (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8 a33554440 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a2050 a33554440 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a8 a134217736 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2056 a134217736 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a8 a536870920 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8200 a536870920 (by decide +kernel) (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8 a2147483656 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0132 first a8200 a2147483656 (by decide +kernel) (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8 a8589934600 ((4,0),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a8 a34359738376 ((4,1),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a8 a137438953480 ((4,2),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a8 a549755813896 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137438953480 a549755813896 (by decide +kernel) (by decide +kernel) r126))

theorem r139 : RobS (insert first (PHP 5 4)) 4 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2 a10 (by decide +kernel) r131)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a2 a34 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a10 a34 (by decide +kernel) (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a2 a130 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a10 a130 (by decide +kernel) (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a2 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a2 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r135)
  · exact Or.inl (branch_weaken a2 a8194 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2050 a8194 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2 a32770 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a2050 a32770 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2 a131074 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a514 a131074 (by decide +kernel) (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a2 a524290 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2050 a524290 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2 a2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a2050 a2097154 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2 a8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0312 first a2050 a8388610 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2 a33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a514 a33554434 (by decide +kernel) (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a2 a134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2050 a134217730 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2 a536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0213 first a2050 a536870914 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2 a2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0312 first a2050 a2147483650 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a2 a34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a2 a137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359738370 a137438953474 (by decide +kernel) (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a2 a549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a34359738370 a549755813890 (by decide +kernel) (by decide +kernel) r129))

theorem r140 : RobS (insert first (PHP 5 4)) 5 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 4 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a0 a2 (by decide +kernel) r139)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a0 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) r139)
  · exact Or.inl (branch_weaken a0 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a0 a32 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8 a32 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a128 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8 a128 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a512 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2 a512 (by decide +kernel) (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a0 a2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8 a2048 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8 a8192 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a8 a32768 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a131072 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2 a131072 (by decide +kernel) (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a0 a524288 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8 a524288 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8 a2097152 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a8 a8388608 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a2 a33554432 (by decide +kernel) (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a0 a134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a8 a134217728 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0213 first a8 a536870912 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0312 first a8 a2147483648 (by decide +kernel) (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a0 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a0 a34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a0 a137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359738368 a137438953472 (by decide +kernel) (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a0 a549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a34359738368 a549755813888 (by decide +kernel) (by decide +kernel) r136))

#print axioms r140

end RUPResearch.KernelLearned1
