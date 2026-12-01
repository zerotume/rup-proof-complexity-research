import KernelDominance7Node25

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a537395200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false)}

def a537395208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false)}

def a537395232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,2),false)}

def a537395712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,2),false)}

def a537397248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,2),false)}

def a537403392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,2),false)}

def a537427968 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,2),false)}

def a537526272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false)}

def a545783808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false)}

def a34897133568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,1),false)}

theorem r416 : RobS (insert first (PHP 5 4)) 3 (↑a537395200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a537395200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537395200 a537395202 (by decide +kernel) r292)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537395200 a537395202 ((0,0),false) (by decide +kernel) (by decide +kernel) r292)
  · exact Or.inl (branch_weaken a537395200 a537395208 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395208 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a537395200 a537395232 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395232 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537395200 a537395328 ((0,3),false) (by decide +kernel) (by decide +kernel) r284)
  · exact Or.inl (branch_weaken a537395200 a537395712 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537395202 a537395712 (by decide +kernel) (by decide +kernel) r292))
  · exact Or.inl (branch_weaken a537395200 a537397248 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397248 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31024 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a537395200 a537403392 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537403392 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537395200 a537427968 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537395328 a537427968 (by decide +kernel) (by decide +kernel) r284))
  · exact Or.inl (branch_weaken a537395200 a537526272 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526272 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537395200 a537395200 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395200 a539492352 ((2,2),false) (by decide +kernel) (by decide +kernel) r176)
  · exact Or.inl (branch_weaken a537395200 a545783808 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783808 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537395200 a570949632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949632 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a537395200 a671612928 ((3,1),false) (by decide +kernel) (by decide +kernel) r162)
  · exact Or.inl (branch_weaken a537395200 a537395200 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395200 a2684878848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878848 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a537395200 a9127329792 ((4,0),false) (by decide +kernel) (by decide +kernel) r215)
  · exact Or.inl (branch_weaken a537395200 a34897133568 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34897133568) (by decide +kernel) (transport p5_24301 p4_1203 a524802 a34897133568 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a537395200 a137976348672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348672 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537395200 a550293209088 ((4,3),false) (by decide +kernel) (by decide +kernel) r204)

def a34078720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false)}

def a34078722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false)}

def a34078728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false)}

def a34079232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false)}

def a34080768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false)}

def a34086912 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false)}

def a34111488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false)}

def a36175872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false)}

def a42467328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false)}

def a34393817088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false)}

theorem r417 : RobS (insert first (PHP 5 4)) 3 (↑a34078720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34078720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34078720 a34078722 (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34078720 a34078722 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a34078720 a34078728 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34078720 a34078752 ((0,2),false) (by decide +kernel) (by decide +kernel) r291)
  · exact Or.inl (branch_weaken a34078720 a34078848 ((0,3),false) (by decide +kernel) (by decide +kernel) r285)
  · exact Or.inl (branch_weaken a34078720 a34079232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34079232 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a34078720 a34080768 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34080768 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31024 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34078720 a34086912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34078752 a34086912 (by decide +kernel) (by decide +kernel) r291))
  · exact Or.inl (branch_weaken a34078720 a34111488 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34078848 a34111488 (by decide +kernel) (by decide +kernel) r285))
  · exact Or.inl (branch_weaken a34078720 a34209792 ((2,0),false) (by decide +kernel) (by decide +kernel) r177)
  · exact Or.inl (branch_weaken a34078720 a34078720 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078720 a36175872 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a34078720 a42467328 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a34078720 a34078720 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078720 a168296448 ((3,1),false) (by decide +kernel) (by decide +kernel) r163)
  · exact Or.inl (branch_weaken a34078720 a570949632 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949632 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34078720 a2181562368 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34078720 a8624013312 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a34078720 a34393817088 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393817088) (by decide +kernel) (transport p5_24301 p4_1023 a524802 a34393817088 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a34078720 a137473032192 ((4,2),false) (by decide +kernel) (by decide +kernel) r214)
  · exact Or.inl (branch_weaken a34078720 a549789892608 ((4,3),false) (by decide +kernel) (by decide +kernel) r205)

def a142606336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false)}

def a142606344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false)}

def a142606464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false)}

def a142606848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false)}

def a142608384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false)}

def a142614528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false)}

def a142639104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false)}

def a142737408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false)}

def a144703488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false)}

def a34502344704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,1),false)}

def a34504837128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r418 : RobS (insert first (PHP 5 4)) 3 (↑a142606336 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a142606336 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142606336 a142606338 (by decide +kernel) r306)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142606336 a142606338 ((0,0),false) (by decide +kernel) (by decide +kernel) r306)
  · exact Or.inl (branch_weaken a142606336 a142606344 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606368 ((0,2),false) (by decide +kernel) (by decide +kernel) r300)
  · exact Or.inl (branch_weaken a142606336 a142606464 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606848 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a142606338 a142606848 (by decide +kernel) (by decide +kernel) r306))
  · exact Or.inl (branch_weaken a142606336 a142608384 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608384 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21034 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142614528 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a142606368 a142614528 (by decide +kernel) (by decide +kernel) r300))
  · exact Or.inl (branch_weaken a142606336 a142639104 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639104 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142737408 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a143130624 ((2,1),false) (by decide +kernel) (by decide +kernel) r166)
  · exact Or.inl (branch_weaken a142606336 a144703488 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703488 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606336 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606336 a176160768 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606336 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606336 a679477248 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477248 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a2290089984 ((3,3),false) (by decide +kernel) (by decide +kernel) r164)
  · exact Or.inl (branch_weaken a142606336 a8732540928 ((4,0),false) (by decide +kernel) (by decide +kernel) r190)
  · exact Or.inl (branch_weaken a142606336 a34502344704 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34502344704) (by decide +kernel) (transport p5_34201 p4_1302 a524802 a34502344704 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a142606336 a137581559808 ((4,2),false) (by decide +kernel) (by decide +kernel) r188)
  · exact Or.inl (branch_weaken a142606336 a549898420224 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420224 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2155872256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false)}

def a2155872258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,3),false)}

def a2155872264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,3),false)}

def a2155872288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,3),false)}

def a2155872384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,3),false)}

def a2155872768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,3),false)}

def a2155874304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,3),false)}

def a2155880448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,3),false)}

def a2155905024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,3),false)}

def a36515610624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,1),false)}

theorem r419 : RobS (insert first (PHP 5 4)) 3 (↑a2155872256 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2155872256 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2155872256 a2155872258 (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2155872256 a2155872258 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2155872256 a2155872264 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2155872256 a2155872288 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872288 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2155872256 a2155872384 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a2155872256 a2155872768 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872768 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a2155872256 a2155874304 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155874304 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a2155872256 a2155880448 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880448 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a2155872256 a2155905024 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155905024 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2155872256 a2156003328 ((2,0),false) (by decide +kernel) (by decide +kernel) r180)
  · exact Or.inl (branch_weaken a2155872256 a2156396544 ((2,1),false) (by decide +kernel) (by decide +kernel) r167)
  · exact Or.inl (branch_weaken a2155872256 a2157969408 ((2,2),false) (by decide +kernel) (by decide +kernel) r178)
  · exact Or.inl (branch_weaken a2155872256 a2155872256 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2155872256 a2189426688 ((3,0),false) (by decide +kernel) (by decide +kernel) r165)
  · exact Or.inl (branch_weaken a2155872256 a2290089984 ((3,1),false) (by decide +kernel) (by decide +kernel) r164)
  · exact Or.inl (branch_weaken a2155872256 a37052481536 ((3,2),false) (by decide +kernel) (by decide +kernel) r187)
  · exact Or.inl (branch_weaken a2155872256 a2155872256 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2155872256 a10745806848 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2155872256 a36515610624 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36515610624) (by decide +kernel) (transport p5_23401 p4_3102 a524802 a36515610624 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2155872256 a139594825728 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2155872256 a551911686144 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911686144 a551911719018 (by decide +kernel) r390))

def a545259520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false)}

def a545259552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,2),false)}

def a545259648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false)}

def a545260032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,2),false)}

def a545261568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,2),false)}

def a545267712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,2),false)}

def a545292288 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,2),false)}

def a545390592 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false)}

def a34904997888 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,1),false)}

theorem r420 : RobS (insert first (PHP 5 4)) 3 (↑a545259520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a545259520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545259520 a545259522 (by decide +kernel) r308)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545259520 a545259522 ((0,0),false) (by decide +kernel) (by decide +kernel) r308)
  · exact Or.inl (branch_weaken a545259520 a545259528 ((0,1),false) (by decide +kernel) (by decide +kernel) r275)
  · exact Or.inl (branch_weaken a545259520 a545259552 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259552 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a545259520 a545259648 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259648 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a545259520 a545260032 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a545259522 a545260032 (by decide +kernel) (by decide +kernel) r308))
  · exact Or.inl (branch_weaken a545259520 a545261568 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a545259528 a545261568 (by decide +kernel) (by decide +kernel) r275))
  · exact Or.inl (branch_weaken a545259520 a545267712 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267712 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a545259520 a545292288 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a545259520 a545390592 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390592 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a545259520 a545783808 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783808 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a545259520 a547356672 ((2,2),false) (by decide +kernel) (by decide +kernel) r179)
  · exact Or.inl (branch_weaken a545259520 a545259520 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259520 a578813952 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813952 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a545259520 a679477248 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477248 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a545259520 a545259520 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259520 a37052481536 ((3,3),false) (by decide +kernel) (by decide +kernel) r187)
  · exact Or.inl (branch_weaken a545259520 a9135194112 ((4,0),false) (by decide +kernel) (by decide +kernel) r186)
  · exact Or.inl (branch_weaken a545259520 a34904997888 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34904997888) (by decide +kernel) (transport p5_43201 p4_1230 a2099202 a34904997888 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a545259520 a137984212992 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212992 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a545259520 a550301073408 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073408 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a41943040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false)}

def a41943042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false)}

def a41943168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false)}

def a41943552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,0),false)}

def a41945088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,0),false)}

def a41951232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,0),false)}

def a41975808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,0),false)}

def a44040192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false)}

def a34401681408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false)}

theorem r421 : RobS (insert first (PHP 5 4)) 3 (↑a41943040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a41943040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41943040 a41943042 (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41943040 a41943042 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a41943040 a41943048 ((0,1),false) (by decide +kernel) (by decide +kernel) r276)
  · exact Or.inl (branch_weaken a41943040 a41943072 ((0,2),false) (by decide +kernel) (by decide +kernel) r307)
  · exact Or.inl (branch_weaken a41943040 a41943168 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a41943552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943552 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a41943040 a41945088 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a41943048 a41945088 (by decide +kernel) (by decide +kernel) r276))
  · exact Or.inl (branch_weaken a41943040 a41951232 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a41943072 a41951232 (by decide +kernel) (by decide +kernel) r307))
  · exact Or.inl (branch_weaken a41943040 a41975808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975808 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a42074112 ((2,0),false) (by decide +kernel) (by decide +kernel) r182)
  · exact Or.inl (branch_weaken a41943040 a42467328 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a41943040 a44040192 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040192 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a41943040 a41943040 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943040 a41943040 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943040 a176160768 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a578813952 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813952 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a2189426688 ((3,3),false) (by decide +kernel) (by decide +kernel) r165)
  · exact Or.inl (branch_weaken a41943040 a8631877632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a41943040 a34401681408 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34401681408) (by decide +kernel) (transport p5_34201 p4_0132 a2099202 a34401681408 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a41943040 a137480896512 ((4,2),false) (by decide +kernel) (by decide +kernel) r189)
  · exact Or.inl (branch_weaken a41943040 a549797756928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8912896 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false)}

def a8912898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false)}

def a8912928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false)}

def a8913408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false)}

def a8914944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false)}

def a8921088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false)}

def a8945664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false)}

def a8598847488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,0),false)}

def a34368651264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,1),false)}

def a137447866368 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,2),false)}

theorem r422 : RobS (insert first (PHP 5 4)) 3 (↑a8912896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8912896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8912896 a8912898 (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8912896 a8912898 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8912896 a8912904 ((0,1),false) (by decide +kernel) (by decide +kernel) r277)
  · exact Or.inl (branch_weaken a8912896 a8912928 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912928 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8912896 a8913024 ((0,3),false) (by decide +kernel) (by decide +kernel) r293)
  · exact Or.inl (branch_weaken a8912896 a8913408 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913408 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8912896 a8914944 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8912904 a8914944 (by decide +kernel) (by decide +kernel) r277))
  · exact Or.inl (branch_weaken a8912896 a8921088 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921088 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8912896 a8945664 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8913024 a8945664 (by decide +kernel) (by decide +kernel) r293))
  · exact Or.inl (branch_weaken a8912896 a137985925152 ((2,0),false) (by decide +kernel) (by decide +kernel) r388)
  · exact Or.inl (branch_weaken a8912896 a8912896 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912896 a8634565122 ((2,2),false) (by decide +kernel) (by decide +kernel) r389)
  · exact Or.inl (branch_weaken a8912896 a8912896 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912896 a42467328 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8912896 a143130624 ((3,1),false) (by decide +kernel) (by decide +kernel) r166)
  · exact Or.inl (branch_weaken a8912896 a545783808 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783808 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8912896 a2156396544 ((3,3),false) (by decide +kernel) (by decide +kernel) r167)
  · exact Or.inl (branch_weaken a8912896 a8598847488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847488 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8912896 a34368651264 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368651264) (by decide +kernel) (transport p5_24013 p4_1302 a522 a34368651264 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8912896 a137447866368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866368 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8912896 a549764726784 ((4,3),false) (by decide +kernel) (by decide +kernel) r195)

def a2621440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false)}

def a2621442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false)}

def a2621568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false)}

def a2621952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false)}

def a2623488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false)}

def a2629632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false)}

def a2654208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false)}

def a8592556032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,0),false)}

def a34362359808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,1),false)}

def a549758435328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,3),false)}

theorem r423 : RobS (insert first (PHP 5 4)) 3 (↑a2621440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2621440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621440 a2621442 (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621440 a2621442 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2621440 a2621448 ((0,1),false) (by decide +kernel) (by decide +kernel) r278)
  · exact Or.inl (branch_weaken a2621440 a2621472 ((0,2),false) (by decide +kernel) (by decide +kernel) r294)
  · exact Or.inl (branch_weaken a2621440 a2621568 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a2621952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621952 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2621440 a2623488 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2621448 a2623488 (by decide +kernel) (by decide +kernel) r278))
  · exact Or.inl (branch_weaken a2621440 a2629632 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2621472 a2629632 (by decide +kernel) (by decide +kernel) r294))
  · exact Or.inl (branch_weaken a2621440 a2654208 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654208 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a551910277248 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2621440 a2621440 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621440 a2621440 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621440 a8634565122 ((2,3),false) (by decide +kernel) (by decide +kernel) r389)
  · exact Or.inl (branch_weaken a2621440 a36175872 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2621440 a136839168 ((3,1),false) (by decide +kernel) (by decide +kernel) r168)
  · exact Or.inl (branch_weaken a2621440 a539492352 ((3,2),false) (by decide +kernel) (by decide +kernel) r176)
  · exact Or.inl (branch_weaken a2621440 a2150105088 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a8592556032 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2621440 a34362359808 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34362359808) (by decide +kernel) (transport p5_24013 p4_1203 a522 a34362359808 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2621440 a137441574912 ((4,2),false) (by decide +kernel) (by decide +kernel) r196)
  · exact Or.inl (branch_weaken a2621440 a549758435328 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a10485760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false)}

def a10485762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false)}

def a10485768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false)}

def a10486272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false)}

def a10487808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false)}

def a10493952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false)}

def a10518528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false)}

def a8600420352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,0),false)}

def a34370224128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,1),false)}

theorem r424 : RobS (insert first (PHP 5 4)) 3 (↑a10485760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10485760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10485760 a10485762 (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10485760 a10485762 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a10485760 a10485768 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485768 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10485760 a10485792 ((0,2),false) (by decide +kernel) (by decide +kernel) r296)
  · exact Or.inl (branch_weaken a10485760 a10485888 ((0,3),false) (by decide +kernel) (by decide +kernel) r295)
  · exact Or.inl (branch_weaken a10485760 a10486272 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10486272 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a10485760 a10487808 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21034 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10485760 a10493952 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10485792 a10493952 (by decide +kernel) (by decide +kernel) r296))
  · exact Or.inl (branch_weaken a10485760 a10518528 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10485888 a10518528 (by decide +kernel) (by decide +kernel) r295))
  · exact Or.inl (branch_weaken a10485760 a34504837128 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a10485760 a8634565122 ((2,1),false) (by decide +kernel) (by decide +kernel) r389)
  · exact Or.inl (branch_weaken a10485760 a10485760 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485760 a10485760 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485760 a44040192 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040192 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a10485760 a144703488 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703488 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10485760 a547356672 ((3,2),false) (by decide +kernel) (by decide +kernel) r179)
  · exact Or.inl (branch_weaken a10485760 a2157969408 ((3,3),false) (by decide +kernel) (by decide +kernel) r178)
  · exact Or.inl (branch_weaken a10485760 a8600420352 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420352 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a10485760 a34370224128 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34370224128) (by decide +kernel) (transport p5_24013 p4_2310 a8202 a34370224128 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a10485760 a137449439232 ((4,2),false) (by decide +kernel) (by decide +kernel) r194)
  · exact Or.inl (branch_weaken a10485760 a549766299648 ((4,3),false) (by decide +kernel) (by decide +kernel) r193)

def a655360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false)}

def a655392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false)}

def a655488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false)}

def a655872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false)}

def a657408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false)}

def a663552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false)}

def a688128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false)}

def a34360393728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,1),false)}

def a137439608832 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,2),false)}

def a549756469248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,3),false)}

theorem r425 : RobS (insert first (PHP 5 4)) 3 (↑a655360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a655360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655360 a655362 (by decide +kernel) r303)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655360 a655362 ((0,0),false) (by decide +kernel) (by decide +kernel) r303)
  · exact Or.inl (branch_weaken a655360 a655368 ((0,1),false) (by decide +kernel) (by decide +kernel) r279)
  · exact Or.inl (branch_weaken a655360 a655392 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655392 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a655360 a655488 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a655872 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a655362 a655872 (by decide +kernel) (by decide +kernel) r303))
  · exact Or.inl (branch_weaken a655360 a657408 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a655368 a657408 (by decide +kernel) (by decide +kernel) r279))
  · exact Or.inl (branch_weaken a655360 a663552 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663552 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a655360 a688128 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688128 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a655360 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655360 a655360 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655360 a551910277248 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a655360 a137985925152 ((2,3),false) (by decide +kernel) (by decide +kernel) r388)
  · exact Or.inl (branch_weaken a655360 a34209792 ((3,0),false) (by decide +kernel) (by decide +kernel) r177)
  · exact Or.inl (branch_weaken a655360 a134873088 ((3,1),false) (by decide +kernel) (by decide +kernel) r169)
  · exact Or.inl (branch_weaken a655360 a537526272 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526272 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a655360 a2148139008 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a8590589952 ((4,0),false) (by decide +kernel) (by decide +kernel) r203)
  · exact Or.inl (branch_weaken a655360 a34360393728 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360393728) (by decide +kernel) (transport p5_24013 p4_1023 a522 a34360393728 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a655360 a137439608832 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a655360 a549756469248 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8519680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false)}

def a8519688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false)}

def a8519712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false)}

def a8520192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false)}

def a8521728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false)}

def a8527872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false)}

def a8552448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false)}

def a34368258048 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,1),false)}

def a137447473152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,2),false)}

theorem r426 : RobS (insert first (PHP 5 4)) 3 (↑a8519680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8519680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519680 a8519682 (by decide +kernel) r310)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519680 a8519682 ((0,0),false) (by decide +kernel) (by decide +kernel) r310)
  · exact Or.inl (branch_weaken a8519680 a8519688 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a8519712 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519712 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8519680 a8519808 ((0,3),false) (by decide +kernel) (by decide +kernel) r297)
  · exact Or.inl (branch_weaken a8519680 a8520192 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8519682 a8520192 (by decide +kernel) (by decide +kernel) r310))
  · exact Or.inl (branch_weaken a8519680 a8521728 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521728 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21034 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a8527872 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527872 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8519680 a8552448 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8519808 a8552448 (by decide +kernel) (by decide +kernel) r297))
  · exact Or.inl (branch_weaken a8519680 a8519680 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519680 a137985925152 ((2,1),false) (by decide +kernel) (by decide +kernel) r388)
  · exact Or.inl (branch_weaken a8519680 a34504837128 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a8519680 a8519680 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519680 a42074112 ((3,0),false) (by decide +kernel) (by decide +kernel) r182)
  · exact Or.inl (branch_weaken a8519680 a142737408 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a545390592 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390592 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8519680 a2156003328 ((3,3),false) (by decide +kernel) (by decide +kernel) r180)
  · exact Or.inl (branch_weaken a8519680 a8598454272 ((4,0),false) (by decide +kernel) (by decide +kernel) r201)
  · exact Or.inl (branch_weaken a8519680 a34368258048 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368258048) (by decide +kernel) (transport p5_24013 p4_0312 a8202 a34368258048 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8519680 a137447473152 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473152 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8519680 a549764333568 ((4,3),false) (by decide +kernel) (by decide +kernel) r197)

def a2228224 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false)}

def a2228232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false)}

def a2228352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false)}

def a2228736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false)}

def a2230272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false)}

def a2236416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false)}

def a2260992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false)}

def a136445952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false)}

def a2149711872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false)}

def a34361966592 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,1),false)}

def a549758042112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,3),false)}

theorem r427 : RobS (insert first (PHP 5 4)) 3 (↑a2228224 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2228224 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2228224 a2228226 (by decide +kernel) r311)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2228224 a2228226 ((0,0),false) (by decide +kernel) (by decide +kernel) r311)
  · exact Or.inl (branch_weaken a2228224 a2228232 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a2228256 ((0,2),false) (by decide +kernel) (by decide +kernel) r298)
  · exact Or.inl (branch_weaken a2228224 a2228352 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228352 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a2228736 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2228226 a2228736 (by decide +kernel) (by decide +kernel) r311))
  · exact Or.inl (branch_weaken a2228224 a2230272 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230272 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21034 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a2236416 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2228256 a2236416 (by decide +kernel) (by decide +kernel) r298))
  · exact Or.inl (branch_weaken a2228224 a2260992 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2260992 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a2228224 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228224 a551910277248 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2228224 a2228224 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228224 a34504837128 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2228224 a35782656 ((3,0),false) (by decide +kernel) (by decide +kernel) r183)
  · exact Or.inl (branch_weaken a2228224 a136445952 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445952 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a539099136 ((3,2),false) (by decide +kernel) (by decide +kernel) r181)
  · exact Or.inl (branch_weaken a2228224 a2149711872 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711872 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a8592162816 ((4,0),false) (by decide +kernel) (by decide +kernel) r202)
  · exact Or.inl (branch_weaken a2228224 a34361966592 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34361966592) (by decide +kernel) (transport p5_24013 p4_0213 a8202 a34361966592 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2228224 a137441181696 ((4,2),false) (by decide +kernel) (by decide +kernel) r198)
  · exact Or.inl (branch_weaken a2228224 a549758042112 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042112 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a136314880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false)}

def a136314888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false)}

def a136314912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,1),false)}

def a136315392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,1),false)}

def a136316928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,1),false)}

def a136323072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,1),false)}

def a136347648 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,1),false)}

def a34496053248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,1),false)}

theorem r428 : RobS (insert first (PHP 5 4)) 3 (↑a136314880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a136314880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136314880 a136314882 (by decide +kernel) r312)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136314880 a136314882 ((0,0),false) (by decide +kernel) (by decide +kernel) r312)
  · exact Or.inl (branch_weaken a136314880 a136314888 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136314912 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314912 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136315008 ((0,3),false) (by decide +kernel) (by decide +kernel) r299)
  · exact Or.inl (branch_weaken a136314880 a136315392 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a136314882 a136315392 (by decide +kernel) (by decide +kernel) r312))
  · exact Or.inl (branch_weaken a136314880 a136316928 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316928 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21034 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136323072 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136323072 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136347648 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a136315008 a136347648 (by decide +kernel) (by decide +kernel) r299))
  · exact Or.inl (branch_weaken a136314880 a136445952 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445952 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136839168 ((2,1),false) (by decide +kernel) (by decide +kernel) r168)
  · exact Or.inl (branch_weaken a136314880 a136314880 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314880 a144703488 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703488 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a169869312 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136314880 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314880 a673185792 ((3,2),false) (by decide +kernel) (by decide +kernel) r170)
  · exact Or.inl (branch_weaken a136314880 a2283798528 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798528 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a8726249472 ((4,0),false) (by decide +kernel) (by decide +kernel) r216)
  · exact Or.inl (branch_weaken a136314880 a34496053248 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34496053248) (by decide +kernel) (transport p5_34201 p4_1203 a524802 a34496053248 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a136314880 a137575268352 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a549892128768 ((4,3),false) (by decide +kernel) (by decide +kernel) r210)

def a134348800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false)}

def a134348802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false)}

def a134348808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false)}

def a134349312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false)}

def a134350848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false)}

def a134356992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false)}

def a134381568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false)}

def a34494087168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false)}

theorem r429 : RobS (insert first (PHP 5 4)) 3 (↑a134348800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134348800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348800 a134348802 (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r387))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348800 a134348802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134348800 a134348808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134348832 ((0,2),false) (by decide +kernel) (by decide +kernel) r302)
  · exact Or.inl (branch_weaken a134348800 a134348928 ((0,3),false) (by decide +kernel) (by decide +kernel) r301)
  · exact Or.inl (branch_weaken a134348800 a134349312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349312 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134348800 a134350848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350848 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21034 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134356992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134348832 a134356992 (by decide +kernel) (by decide +kernel) r302))
  · exact Or.inl (branch_weaken a134348800 a134381568 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134348928 a134381568 (by decide +kernel) (by decide +kernel) r301))
  · exact Or.inl (branch_weaken a134348800 a134348800 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348800 a134873088 ((2,1),false) (by decide +kernel) (by decide +kernel) r169)
  · exact Or.inl (branch_weaken a134348800 a136445952 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445952 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a142737408 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a167903232 ((3,0),false) (by decide +kernel) (by decide +kernel) r172)
  · exact Or.inl (branch_weaken a134348800 a134348800 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348800 a671219712 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219712 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134348800 a2281832448 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134348800 a8724283392 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283392 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134348800 a34494087168 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494087168) (by decide +kernel) (transport p5_34201 p4_1023 a524802 a34494087168 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134348800 a137573302272 ((4,2),false) (by decide +kernel) (by decide +kernel) r217)
  · exact Or.inl (branch_weaken a134348800 a549890162688 ((4,3),false) (by decide +kernel) (by decide +kernel) r211)

def a538968064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false)}

def a538968066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,2),false)}

def a538968072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false)}

def a538968096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,2),false)}

def a538968192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,2),false)}

def a538968576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,2),false)}

def a538970112 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,2),false)}

def a538976256 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,2),false)}

def a539000832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,2),false)}

def a34898706432 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,1),false)}

theorem r430 : RobS (insert first (PHP 5 4)) 3 (↑a538968064 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a538968064 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a538968064 a538968066 (by decide +kernel) (cube_mono a538968066 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a538968064 a538968066 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968066 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a538968064 a538968072 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968072 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a538968064 a538968096 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968096 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a538968064 a538968192 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968192 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a538968064 a538968576 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968576 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a538968064 a538970112 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970112 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a538968064 a538976256 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538976256 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a538968064 a539000832 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000832 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a538968064 a539099136 ((2,0),false) (by decide +kernel) (by decide +kernel) r181)
  · exact Or.inl (branch_weaken a538968064 a539492352 ((2,1),false) (by decide +kernel) (by decide +kernel) r176)
  · exact Or.inl (branch_weaken a538968064 a538968064 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a538968064 a547356672 ((2,3),false) (by decide +kernel) (by decide +kernel) r179)
  · exact Or.inl (branch_weaken a538968064 a572522496 ((3,0),false) (by decide +kernel) (by decide +kernel) r174)
  · exact Or.inl (branch_weaken a538968064 a673185792 ((3,1),false) (by decide +kernel) (by decide +kernel) r170)
  · exact Or.inl (branch_weaken a538968064 a538968064 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a538968064 a2686451712 ((3,3),false) (by decide +kernel) (by decide +kernel) r171)
  · exact Or.inl (branch_weaken a538968064 a9128902656 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902656 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a538968064 a34898706432 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34898706432) (by decide +kernel) (transport p5_23401 p4_2103 a524802 a34898706432 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a538968064 a137977921536 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137977921536 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a538968064 a550294781952 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781952 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2149580800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false)}

def a2149580832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,3),false)}

def a2149580928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,3),false)}

def a2149581312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,3),false)}

def a2149582848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,3),false)}

def a2149588992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,3),false)}

def a2149613568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,3),false)}

def a36509319168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,1),false)}

theorem r431 : RobS (insert first (PHP 5 4)) 3 (↑a2149580800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2149580800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149580800 a2149580802 (by decide +kernel) r313)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149580800 a2149580802 ((0,0),false) (by decide +kernel) (by decide +kernel) r313)
  · exact Or.inl (branch_weaken a2149580800 a2149580808 ((0,1),false) (by decide +kernel) (by decide +kernel) r280)
  · exact Or.inl (branch_weaken a2149580800 a2149580832 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580832 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149580928 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580928 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149581312 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2149580802 a2149581312 (by decide +kernel) (by decide +kernel) r313))
  · exact Or.inl (branch_weaken a2149580800 a2149582848 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2149580808 a2149582848 (by decide +kernel) (by decide +kernel) r280))
  · exact Or.inl (branch_weaken a2149580800 a2149588992 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149588992 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149613568 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149711872 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711872 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2150105088 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149580800 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580800 a2157969408 ((2,3),false) (by decide +kernel) (by decide +kernel) r178)
  · exact Or.inl (branch_weaken a2149580800 a2183135232 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2283798528 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798528 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2686451712 ((3,2),false) (by decide +kernel) (by decide +kernel) r171)
  · exact Or.inl (branch_weaken a2149580800 a2149580800 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580800 a10739515392 ((4,0),false) (by decide +kernel) (by decide +kernel) r206)
  · exact Or.inl (branch_weaken a2149580800 a36509319168 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36509319168) (by decide +kernel) (transport p5_42301 p4_1230 a2099202 a36509319168 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2149580800 a139588534272 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534272 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a551905394688 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394688 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r431

end RUPResearch.KernelDominance7
