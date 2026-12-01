import KernelLearned1Node14

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r120 : RobS (insert first (PHP 5 4)) 2 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8396808 a8396810 (by decide +kernel) r62)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8396808 a8396810 ((0,0),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a8396808 a8396808 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8396840 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8390696 a8396840 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a8396808 a8396936 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0312 first a8390696 a8396936 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a8396808 a8397320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8396810 a8397320 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a8396808 a8398856 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8390696 a8398856 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8429576 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_12034 p4_0321 first a8390696 a8429576 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a8396808 a8527880 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a8396810 a8527880 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a8396808 a8921096 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0132 first a8390696 a8921096 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a8396808 a10493960 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_21034 p4_0231 first a8390696 a10493960 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a41951240 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a2149582850 a41951240 (by decide +kernel) (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8396808 a142614536 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2149582856 a142614536 (by decide +kernel) (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a8396808 a545267720 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_13024 p4_0213 first a2149582856 a545267720 (by decide +kernel) (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a8396808 a2155880456 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_23014 p4_0312 first a2149582856 a2155880456 (by decide +kernel) (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a8396808 a8598331400 ((4,0),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a8396808 a34368135176 ((4,1),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a8396808 a137447350280 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a34368135176 a137447350280 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a8396808 a549764210696 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a34368135176 a549764210696 (by decide +kernel) (by decide +kernel) r63))

theorem r121 : RobS (insert first (PHP 5 4)) 2 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099202 a2099210 (by decide +kernel) r61)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099202 a2099202 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a2099202 a2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a2099210 a2099234 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a2099202 a2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8396810 a2099330 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a2099202 a2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097674 a2099714 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a534530 a2107394 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a2099202 a2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8398850 a2131970 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a2099202 a2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a2097674 a2230274 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a2099202 a2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a534530 a2623490 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0231 first a8398850 a10487810 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a2099202 a35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a537395714 a35653634 (by decide +kernel) (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a2099202 a136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a537397250 a136316930 (by decide +kernel) (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2099202 a538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02314 p4_0213 first a537397250 a538970114 (by decide +kernel) (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2099202 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a2099202 a8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a2099202 a34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a2099202 a137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a34361837570 a137441052674 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a2099202 a549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) r67)

theorem r122 : RobS (insert first (PHP 5 4)) 2 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35

theorem r123 : RobS (insert first (PHP 5 4)) 2 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623620777 a8623622825 (by decide +kernel) r87)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623620777 a8623620777 ((0,0),true) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623622825 ((1,1),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a8623620777 a8623628969 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8623620777 a8623653545 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8623622825 a8623653545 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8624145065 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8623622825 a8624145065 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8623620777 a8625717929 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a8623622825 a8625717929 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8623620777 a8632009385 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0312 first a8623622825 a8632009385 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8757838505 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8623622825 a8757838505 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8623620777 a9160491689 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0213 first a8623622825 a9160491689 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8623620777 a10771104425 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0312 first a8623622825 a10771104425 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a42983359145 ((4,1),false) (by decide +kernel) (by decide +kernel) r79)
  · exact Or.inl (branch_weaken a8623620777 a146062574249 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a42983359145 a146062574249 (by decide +kernel) (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a8623620777 a558379434665 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a42983359145 a558379434665 (by decide +kernel) (by decide +kernel) r79))

theorem r124 : RobS (insert first (PHP 5 4)) 3 (↑a42949672960 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a42949672960) (by decide +kernel) (transport p5_40123 p4_0123 a10 a42949672960 (by decide +kernel) RUPResearch.KernelBase.r38)

theorem r125 : RobS (insert first (PHP 5 4)) 3 (↑a34359738376 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738376) (by decide +kernel) (transport p5_04123 p4_1023 a514 a34359738376 (by decide +kernel) RUPResearch.KernelBase.r39)

theorem r126 : RobS (insert first (PHP 5 4)) 3 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 3 (↑a137438953480) (by decide +kernel) (transport p5_04123 p4_1203 a2050 a137438953480 (by decide +kernel) RUPResearch.KernelBase.r40)

theorem r127 : RobS (insert first (PHP 5 4)) 3 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934594 a8589934602 (by decide +kernel) r95)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a8589934602 ((0,1),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a8589934594 a8589934626 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589934602 a8589934626 (by decide +kernel) (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a8589934594 a8589934722 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8589934602 a8589934722 (by decide +kernel) (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a8589934594 a8589935106 ((1,0),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a8589934594 a8589936642 ((1,1),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a8589934594 a8589942786 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589936642 a8589942786 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934594 a8589967362 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8589936642 a8589967362 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934594 a8590065666 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589935106 a8590065666 (by decide +kernel) (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a8589934594 a8590458882 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589936642 a8590458882 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934594 a8592031746 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a8589936642 a8592031746 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934594 a8598323202 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0312 first a8589936642 a8598323202 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934594 a8623489026 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589935106 a8623489026 (by decide +kernel) (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a8589934594 a8724152322 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589936642 a8724152322 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934594 a9126805506 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0213 first a8589936642 a9126805506 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934594 a10737418242 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0312 first a8589936642 a10737418242 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a42949672962 ((4,1),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a8589934594 a146028888066 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a42949672962 a146028888066 (by decide +kernel) (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a8589934594 a558345748482 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a42949672962 a558345748482 (by decide +kernel) (by decide +kernel) r90))

#print axioms r127

end RUPResearch.KernelLearned1
