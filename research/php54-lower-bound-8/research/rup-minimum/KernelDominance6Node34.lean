import KernelDominance6Node33

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8519680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false)}

def a8519688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false)}

def a8519712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false)}

def a8520192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false)}

def a8521728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false)}

def a8527872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false)}

def a8552448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false)}

theorem r544 : RobS (insert first (PHP 5 4)) 3 (↑a8519680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8519680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519680 a8519682 (by decide +kernel) r408)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519680 a8519682 ((0,0),false) (by decide +kernel) (by decide +kernel) r408)
  · exact Or.inl (branch_weaken a8519680 a8519688 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8519680 a8519712 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519712 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8519680 a8519808 ((0,3),false) (by decide +kernel) (by decide +kernel) r379)
  · exact Or.inl (branch_weaken a8519680 a8520192 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8519682 a8520192 (by decide +kernel) (by decide +kernel) r408))
  · exact Or.inl (branch_weaken a8519680 a8521728 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521728 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8519680 a8527872 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527872 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8519680 a8552448 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8519808 a8552448 (by decide +kernel) (by decide +kernel) r379))
  · exact Or.inl (branch_weaken a8519680 a8519680 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519680 a137985925152 ((2,1),false) (by decide +kernel) (by decide +kernel) r482)
  · exact Or.inl (branch_weaken a8519680 a34504837128 ((2,2),false) (by decide +kernel) (by decide +kernel) r483)
  · exact Or.inl (branch_weaken a8519680 a8519680 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519680 a42074112 ((3,0),false) (by decide +kernel) (by decide +kernel) r294)
  · exact Or.inl (branch_weaken a8519680 a142737408 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8519680 a545390592 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390592 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8519680 a2156003328 ((3,3),false) (by decide +kernel) (by decide +kernel) r291)
  · exact Or.inl (branch_weaken a8519680 a8598454272 ((4,0),false) (by decide +kernel) (by decide +kernel) r255)
  · exact Or.inl (branch_weaken a8519680 a34368258048 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258048 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8519680 a137447473152 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473152 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8519680 a549764333568 ((4,3),false) (by decide +kernel) (by decide +kernel) r246)

def a2228224 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false)}

def a2228232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false)}

def a2228352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false)}

def a2228736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false)}

def a2230272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false)}

def a2236416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false)}

def a2260992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false)}

def a136445952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false)}

def a2149711872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false)}

theorem r545 : RobS (insert first (PHP 5 4)) 3 (↑a2228224 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2228224 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2228224 a2228226 (by decide +kernel) r415)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2228224 a2228226 ((0,0),false) (by decide +kernel) (by decide +kernel) r415)
  · exact Or.inl (branch_weaken a2228224 a2228232 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2228224 a2228256 ((0,2),false) (by decide +kernel) (by decide +kernel) r380)
  · exact Or.inl (branch_weaken a2228224 a2228352 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228352 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a2228736 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2228226 a2228736 (by decide +kernel) (by decide +kernel) r415))
  · exact Or.inl (branch_weaken a2228224 a2230272 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230272 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2228224 a2236416 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2228256 a2236416 (by decide +kernel) (by decide +kernel) r380))
  · exact Or.inl (branch_weaken a2228224 a2260992 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2260992 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a2228224 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228224 a551910277248 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2228224 a2228224 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228224 a34504837128 ((2,3),false) (by decide +kernel) (by decide +kernel) r483)
  · exact Or.inl (branch_weaken a2228224 a35782656 ((3,0),false) (by decide +kernel) (by decide +kernel) r297)
  · exact Or.inl (branch_weaken a2228224 a136445952 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445952 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2228224 a539099136 ((3,2),false) (by decide +kernel) (by decide +kernel) r292)
  · exact Or.inl (branch_weaken a2228224 a2149711872 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711872 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2228224 a8592162816 ((4,0),false) (by decide +kernel) (by decide +kernel) r257)
  · exact Or.inl (branch_weaken a2228224 a34361966592 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966592 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2228224 a137441181696 ((4,2),false) (by decide +kernel) (by decide +kernel) r247)
  · exact Or.inl (branch_weaken a2228224 a549758042112 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042112 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a655360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false)}

def a655392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false)}

def a655488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false)}

def a655872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false)}

def a657408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false)}

def a663552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false)}

def a688128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false)}

def a537526272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false)}

def a2148139008 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false)}

def a137439608832 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,2),false)}

def a549756469248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,3),false)}

theorem r546 : RobS (insert first (PHP 5 4)) 3 (↑a655360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a655360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655360 a655362 (by decide +kernel) r418)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655360 a655362 ((0,0),false) (by decide +kernel) (by decide +kernel) r418)
  · exact Or.inl (branch_weaken a655360 a655368 ((0,1),false) (by decide +kernel) (by decide +kernel) r410)
  · exact Or.inl (branch_weaken a655360 a655392 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655392 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a655360 a655488 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a655872 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a655362 a655872 (by decide +kernel) (by decide +kernel) r418))
  · exact Or.inl (branch_weaken a655360 a657408 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a655368 a657408 (by decide +kernel) (by decide +kernel) r410))
  · exact Or.inl (branch_weaken a655360 a663552 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663552 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a655360 a688128 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688128 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a655360 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655360 a655360 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655360 a551910277248 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a655360 a137985925152 ((2,3),false) (by decide +kernel) (by decide +kernel) r482)
  · exact Or.inl (branch_weaken a655360 a34209792 ((3,0),false) (by decide +kernel) (by decide +kernel) r298)
  · exact Or.inl (branch_weaken a655360 a134873088 ((3,1),false) (by decide +kernel) (by decide +kernel) r296)
  · exact Or.inl (branch_weaken a655360 a537526272 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526272 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a655360 a2148139008 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a8590589952 ((4,0),false) (by decide +kernel) (by decide +kernel) r259)
  · exact Or.inl (branch_weaken a655360 a34360393728 ((4,1),false) (by decide +kernel) (by decide +kernel) r258)
  · exact Or.inl (branch_weaken a655360 a137439608832 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a655360 a549756469248 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a549756338176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,3),false)}

def a549756338184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,3),false)}

def a549756338304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,3),false)}

def a549756338688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,3),false)}

def a549756340224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,3),false)}

def a549756346368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,3),false)}

def a549756370944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,3),false)}

theorem r547 : RobS (insert first (PHP 5 4)) 3 (↑a549756338176 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549756338176 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338176 a549756338178 (by decide +kernel) r419)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338176 a549756338178 ((0,0),false) (by decide +kernel) (by decide +kernel) r419)
  · exact Or.inl (branch_weaken a549756338176 a549756338184 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756338208 ((0,2),false) (by decide +kernel) (by decide +kernel) r382)
  · exact Or.inl (branch_weaken a549756338176 a549756338304 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756338688 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549756338178 a549756338688 (by decide +kernel) (by decide +kernel) r419))
  · exact Or.inl (branch_weaken a549756338176 a549756340224 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340224 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756346368 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549756338208 a549756346368 (by decide +kernel) (by decide +kernel) r382))
  · exact Or.inl (branch_weaken a549756338176 a549756370944 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370944 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756469248 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756338176 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338176 a549758435328 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549764726784 ((2,3),false) (by decide +kernel) (by decide +kernel) r244)
  · exact Or.inl (branch_weaken a549756338176 a549789892608 ((3,0),false) (by decide +kernel) (by decide +kernel) r275)
  · exact Or.inl (branch_weaken a549756338176 a549890555904 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a550293209088 ((3,2),false) (by decide +kernel) (by decide +kernel) r273)
  · exact Or.inl (branch_weaken a549756338176 a551903821824 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a558346272768 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a584116076544 ((4,1),false) (by decide +kernel) (by decide +kernel) r248)
  · exact Or.inl (branch_weaken a549756338176 a687195291648 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756338176 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439477760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,2),false)}

def a137439477768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,2),false)}

def a137439477792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,2),false)}

def a137439478272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,2),false)}

def a137439479808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,2),false)}

def a137439485952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,2),false)}

def a137439510528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,2),false)}

theorem r548 : RobS (insert first (PHP 5 4)) 3 (↑a137439477760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137439477760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477760 a137439477762 (by decide +kernel) r420)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477760 a137439477762 ((0,0),false) (by decide +kernel) (by decide +kernel) r420)
  · exact Or.inl (branch_weaken a137439477760 a137439477768 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439477760 a137439477792 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477792 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439477760 a137439477888 ((0,3),false) (by decide +kernel) (by decide +kernel) r381)
  · exact Or.inl (branch_weaken a137439477760 a137439478272 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439477762 a137439478272 (by decide +kernel) (by decide +kernel) r420))
  · exact Or.inl (branch_weaken a137439477760 a137439479808 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479808 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439477760 a137439485952 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439485952 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439477760 a137439510528 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439477888 a137439510528 (by decide +kernel) (by decide +kernel) r381))
  · exact Or.inl (branch_weaken a137439477760 a137439608832 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439477760 a137439477760 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477760 a137441574912 ((2,2),false) (by decide +kernel) (by decide +kernel) r245)
  · exact Or.inl (branch_weaken a137439477760 a137447866368 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866368 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439477760 a137473032192 ((3,0),false) (by decide +kernel) (by decide +kernel) r282)
  · exact Or.inl (branch_weaken a137439477760 a137573695488 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439477760 a137976348672 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348672 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439477760 a139586961408 ((3,3),false) (by decide +kernel) (by decide +kernel) r268)
  · exact Or.inl (branch_weaken a137439477760 a146029412352 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412352 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439477760 a171799216128 ((4,1),false) (by decide +kernel) (by decide +kernel) r249)
  · exact Or.inl (branch_weaken a137439477760 a137439477760 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477760 a687195291648 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a549755944960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,3),false)}

def a549755944962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,3),false)}

def a549755945088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,3),false)}

def a549755945472 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,3),false)}

def a549755947008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,3),false)}

def a549755953152 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,3),false)}

def a549755977728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,3),false)}

theorem r549 : RobS (insert first (PHP 5 4)) 3 (↑a549755944960 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755944960 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755944960 a549755944962 (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755944960 a549755944962 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755944960 a549755944968 ((0,1),false) (by decide +kernel) (by decide +kernel) r416)
  · exact Or.inl (branch_weaken a549755944960 a549755944992 ((0,2),false) (by decide +kernel) (by decide +kernel) r384)
  · exact Or.inl (branch_weaken a549755944960 a549755945088 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549755945472 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945472 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755944960 a549755947008 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755944968 a549755947008 (by decide +kernel) (by decide +kernel) r416))
  · exact Or.inl (branch_weaken a549755944960 a549755953152 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755944992 a549755953152 (by decide +kernel) (by decide +kernel) r384))
  · exact Or.inl (branch_weaken a549755944960 a549755977728 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977728 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549755944960 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944960 a549756469248 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549758042112 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042112 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549764333568 ((2,3),false) (by decide +kernel) (by decide +kernel) r246)
  · exact Or.inl (branch_weaken a549755944960 a549789499392 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755944960 a549890162688 ((3,1),false) (by decide +kernel) (by decide +kernel) r285)
  · exact Or.inl (branch_weaken a549755944960 a550292815872 ((3,2),false) (by decide +kernel) (by decide +kernel) r279)
  · exact Or.inl (branch_weaken a549755944960 a551903428608 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a558345879552 ((4,0),false) (by decide +kernel) (by decide +kernel) r250)
  · exact Or.inl (branch_weaken a549755944960 a584115683328 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683328 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755944960 a687194898432 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898432 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549755944960 a549755944960 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439084544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,2),false)}

def a137439084546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,2),false)}

def a137439084576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,2),false)}

def a137439085056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,2),false)}

def a137439086592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,2),false)}

def a137439092736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,2),false)}

def a137439117312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,2),false)}

theorem r550 : RobS (insert first (PHP 5 4)) 3 (↑a137439084544 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137439084544 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439084544 a137439084546 (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439084544 a137439084546 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137439084544 a137439084552 ((0,1),false) (by decide +kernel) (by decide +kernel) r417)
  · exact Or.inl (branch_weaken a137439084544 a137439084576 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084576 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439084544 a137439084672 ((0,3),false) (by decide +kernel) (by decide +kernel) r383)
  · exact Or.inl (branch_weaken a137439084544 a137439085056 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439085056 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137439084544 a137439086592 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439084552 a137439086592 (by decide +kernel) (by decide +kernel) r417))
  · exact Or.inl (branch_weaken a137439084544 a137439092736 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092736 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439084544 a137439117312 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439084672 a137439117312 (by decide +kernel) (by decide +kernel) r383))
  · exact Or.inl (branch_weaken a137439084544 a137439084544 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084544 a137439608832 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439084544 a137441181696 ((2,2),false) (by decide +kernel) (by decide +kernel) r247)
  · exact Or.inl (branch_weaken a137439084544 a137447473152 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473152 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439084544 a137472638976 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638976 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137439084544 a137573302272 ((3,1),false) (by decide +kernel) (by decide +kernel) r286)
  · exact Or.inl (branch_weaken a137439084544 a137975955456 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955456 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137439084544 a139586568192 ((3,3),false) (by decide +kernel) (by decide +kernel) r269)
  · exact Or.inl (branch_weaken a137439084544 a146029019136 ((4,0),false) (by decide +kernel) (by decide +kernel) r251)
  · exact Or.inl (branch_weaken a137439084544 a171798822912 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798822912 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137439084544 a137439084544 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084544 a687194898432 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898432 a725883159042 (by decide +kernel) r479))

def a34360262656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false)}

def a34360262658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false)}

def a34360262664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,1),false)}

def a34360262688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,1),false)}

def a34360262784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,1),false)}

def a34360263168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,1),false)}

def a34360264704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,1),false)}

def a34360270848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,1),false)}

def a34360295424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,1),false)}

theorem r551 : RobS (insert first (PHP 5 4)) 3 (↑a34360262656 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34360262656 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34360262656 a34360262658 (by decide +kernel) (cube_mono a34360262658 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34360262656 a34360262658 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262658 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34360262656 a34360262664 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262664 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34360262656 a34360262688 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262688 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34360262656 a34360262784 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262784 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34360262656 a34360263168 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360263168 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34360262656 a34360264704 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360264704 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34360262656 a34360270848 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360270848 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34360262656 a34360295424 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360295424 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34360262656 a34360393728 ((2,0),false) (by decide +kernel) (by decide +kernel) r258)
  · exact Or.inl (branch_weaken a34360262656 a34360262656 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34360262656 a34362359808 ((2,2),false) (by decide +kernel) (by decide +kernel) r256)
  · exact Or.inl (branch_weaken a34360262656 a34368651264 ((2,3),false) (by decide +kernel) (by decide +kernel) r254)
  · exact Or.inl (branch_weaken a34360262656 a34393817088 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817088 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34360262656 a34494480384 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494480384 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34360262656 a34897133568 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897133568 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34360262656 a36507746304 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507746304 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34360262656 a42950197248 ((4,0),false) (by decide +kernel) (by decide +kernel) r252)
  · exact Or.inl (branch_weaken a34360262656 a34360262656 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34360262656 a171799216128 ((4,2),false) (by decide +kernel) (by decide +kernel) r249)
  · exact Or.inl (branch_weaken a34360262656 a584116076544 ((4,3),false) (by decide +kernel) (by decide +kernel) r248)

def a8590065664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false)}

def a8590065666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false)}

def a8590065672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false)}

def a8590065696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,0),false)}

def a8590065792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false)}

def a8590066176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,0),false)}

def a8590067712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,0),false)}

def a8590073856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,0),false)}

def a8590098432 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,0),false)}

theorem r552 : RobS (insert first (PHP 5 4)) 3 (↑a8590065664 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8590065664 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590065664 a8590065666 (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590065664 a8590065666 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8590065664 a8590065672 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8590065664 a8590065696 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065696 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8590065664 a8590065792 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8590065664 a8590066176 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590066176 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8590065664 a8590067712 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590067712 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8590065664 a8590073856 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073856 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8590065664 a8590098432 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098432 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8590065664 a8590065664 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590065664 a8590589952 ((2,1),false) (by decide +kernel) (by decide +kernel) r259)
  · exact Or.inl (branch_weaken a8590065664 a8592162816 ((2,2),false) (by decide +kernel) (by decide +kernel) r257)
  · exact Or.inl (branch_weaken a8590065664 a8598454272 ((2,3),false) (by decide +kernel) (by decide +kernel) r255)
  · exact Or.inl (branch_weaken a8590065664 a8623620096 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8590065664 a8724283392 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283392 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8590065664 a9126936576 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936576 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8590065664 a10737549312 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549312 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8590065664 a8590065664 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590065664 a42949804032 ((4,1),false) (by decide +kernel) (by decide +kernel) r253)
  · exact Or.inl (branch_weaken a8590065664 a146029019136 ((4,2),false) (by decide +kernel) (by decide +kernel) r251)
  · exact Or.inl (branch_weaken a8590065664 a558345879552 ((4,3),false) (by decide +kernel) (by decide +kernel) r250)

def a8590458880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false)}

def a8590458882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false)}

def a8590458888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,0),false)}

def a8590459392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,0),false)}

def a8590460928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,0),false)}

def a8590467072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,0),false)}

def a8590491648 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,0),false)}

theorem r553 : RobS (insert first (PHP 5 4)) 3 (↑a8590458880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8590458880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590458880 a8590458882 (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590458880 a8590458882 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8590458880 a8590458888 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8590458880 a8590458912 ((0,2),false) (by decide +kernel) (by decide +kernel) r387)
  · exact Or.inl (branch_weaken a8590458880 a8590459008 ((0,3),false) (by decide +kernel) (by decide +kernel) r385)
  · exact Or.inl (branch_weaken a8590458880 a8590459392 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459392 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8590458880 a8590460928 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590460928 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8590458880 a8590467072 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8590458912 a8590467072 (by decide +kernel) (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a8590458880 a8590491648 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8590459008 a8590491648 (by decide +kernel) (by decide +kernel) r385))
  · exact Or.inl (branch_weaken a8590458880 a8590589952 ((2,0),false) (by decide +kernel) (by decide +kernel) r259)
  · exact Or.inl (branch_weaken a8590458880 a8590458880 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458880 a8592556032 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8590458880 a8598847488 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847488 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8590458880 a8624013312 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8590458880 a8724676608 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676608 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8590458880 a9127329792 ((3,2),false) (by decide +kernel) (by decide +kernel) r280)
  · exact Or.inl (branch_weaken a8590458880 a10737942528 ((3,3),false) (by decide +kernel) (by decide +kernel) r270)
  · exact Or.inl (branch_weaken a8590458880 a8590458880 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458880 a42950197248 ((4,1),false) (by decide +kernel) (by decide +kernel) r252)
  · exact Or.inl (branch_weaken a8590458880 a146029412352 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412352 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8590458880 a558346272768 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a34359869440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,1),false)}

def a34359869442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,1),false)}

def a34359869448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false)}

def a34359869952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,1),false)}

def a34359871488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,1),false)}

def a34359877632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,1),false)}

def a34359902208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,1),false)}

theorem r554 : RobS (insert first (PHP 5 4)) 3 (↑a34359869440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34359869440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359869440 a34359869442 (by decide +kernel) (cube_mono a34359869442 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359869440 a34359869442 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869442 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34359869440 a34359869448 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869448 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359869440 a34359869472 ((0,2),false) (by decide +kernel) (by decide +kernel) r388)
  · exact Or.inl (branch_weaken a34359869440 a34359869568 ((0,3),false) (by decide +kernel) (by decide +kernel) r386)
  · exact Or.inl (branch_weaken a34359869440 a34359869952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869952 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34359869440 a34359871488 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359871488 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359869440 a34359877632 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359869472 a34359877632 (by decide +kernel) (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a34359869440 a34359902208 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359869568 a34359902208 (by decide +kernel) (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a34359869440 a34359869440 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359869440 a34360393728 ((2,1),false) (by decide +kernel) (by decide +kernel) r258)
  · exact Or.inl (branch_weaken a34359869440 a34361966592 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966592 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359869440 a34368258048 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258048 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359869440 a34393423872 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393423872 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34359869440 a34494087168 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494087168 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34359869440 a34896740352 ((3,2),false) (by decide +kernel) (by decide +kernel) r281)
  · exact Or.inl (branch_weaken a34359869440 a36507353088 ((3,3),false) (by decide +kernel) (by decide +kernel) r271)
  · exact Or.inl (branch_weaken a34359869440 a42949804032 ((4,0),false) (by decide +kernel) (by decide +kernel) r253)
  · exact Or.inl (branch_weaken a34359869440 a34359869440 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359869440 a171798822912 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798822912 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34359869440 a584115683328 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683328 a725883159042 (by decide +kernel) r479))

def a538968064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false)}

def a538968066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,2),false)}

def a538968072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false)}

def a538968096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,2),false)}

def a538968192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,2),false)}

def a538968576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,2),false)}

def a538970112 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,2),false)}

def a538976256 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,2),false)}

def a539000832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,2),false)}

theorem r555 : RobS (insert first (PHP 5 4)) 3 (↑a538968064 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a538968064 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a538968064 a538968066 (by decide +kernel) (cube_mono a538968066 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a538968064 a538968066 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968066 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a538968064 a538968072 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968072 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a538968064 a538968096 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968096 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a538968064 a538968192 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968192 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a538968064 a538968576 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968576 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a538968064 a538970112 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970112 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a538968064 a538976256 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538976256 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a538968064 a539000832 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000832 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a538968064 a539099136 ((2,0),false) (by decide +kernel) (by decide +kernel) r292)
  · exact Or.inl (branch_weaken a538968064 a539492352 ((2,1),false) (by decide +kernel) (by decide +kernel) r290)
  · exact Or.inl (branch_weaken a538968064 a538968064 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a538968064 a547356672 ((2,3),false) (by decide +kernel) (by decide +kernel) r288)
  · exact Or.inl (branch_weaken a538968064 a572522496 ((3,0),false) (by decide +kernel) (by decide +kernel) r266)
  · exact Or.inl (branch_weaken a538968064 a673185792 ((3,1),false) (by decide +kernel) (by decide +kernel) r264)
  · exact Or.inl (branch_weaken a538968064 a538968064 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a538968064 a2686451712 ((3,3),false) (by decide +kernel) (by decide +kernel) r262)
  · exact Or.inl (branch_weaken a538968064 a9128902656 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902656 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a538968064 a34898706432 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898706432 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a538968064 a137977921536 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137977921536 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a538968064 a550294781952 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781952 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2149580800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false)}

def a2149580832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,3),false)}

def a2149580928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,3),false)}

def a2149581312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,3),false)}

def a2149582848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,3),false)}

def a2149588992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,3),false)}

def a2149613568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,3),false)}

theorem r556 : RobS (insert first (PHP 5 4)) 3 (↑a2149580800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2149580800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149580800 a2149580802 (by decide +kernel) r427)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149580800 a2149580802 ((0,0),false) (by decide +kernel) (by decide +kernel) r427)
  · exact Or.inl (branch_weaken a2149580800 a2149580808 ((0,1),false) (by decide +kernel) (by decide +kernel) r421)
  · exact Or.inl (branch_weaken a2149580800 a2149580832 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580832 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149580928 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580928 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149581312 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2149580802 a2149581312 (by decide +kernel) (by decide +kernel) r427))
  · exact Or.inl (branch_weaken a2149580800 a2149582848 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2149580808 a2149582848 (by decide +kernel) (by decide +kernel) r421))
  · exact Or.inl (branch_weaken a2149580800 a2149588992 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149588992 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149613568 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149711872 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711872 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2150105088 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2149580800 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580800 a2157969408 ((2,3),false) (by decide +kernel) (by decide +kernel) r287)
  · exact Or.inl (branch_weaken a2149580800 a2183135232 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2283798528 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798528 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a2686451712 ((3,2),false) (by decide +kernel) (by decide +kernel) r262)
  · exact Or.inl (branch_weaken a2149580800 a2149580800 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580800 a10739515392 ((4,0),false) (by decide +kernel) (by decide +kernel) r261)
  · exact Or.inl (branch_weaken a2149580800 a36509319168 ((4,1),false) (by decide +kernel) (by decide +kernel) r260)
  · exact Or.inl (branch_weaken a2149580800 a139588534272 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534272 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2149580800 a551905394688 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394688 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a134742016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false)}

def a134742018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false)}

def a134742024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false)}

def a134742048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false)}

def a134742144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false)}

def a134742528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,1),false)}

def a134744064 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,1),false)}

def a134750208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,1),false)}

def a134774784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,1),false)}

theorem r557 : RobS (insert first (PHP 5 4)) 3 (↑a134742016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134742016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134742016 a134742018 (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134742016 a134742018 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134742016 a134742024 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134742016 a134742048 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742048 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134742016 a134742144 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134742016 a134742528 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742528 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134742016 a134744064 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134744064 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134742016 a134750208 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134750208 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134742016 a134774784 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774784 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a134742016 a134873088 ((2,0),false) (by decide +kernel) (by decide +kernel) r296)
  · exact Or.inl (branch_weaken a134742016 a134742016 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134742016 a136839168 ((2,2),false) (by decide +kernel) (by decide +kernel) r295)
  · exact Or.inl (branch_weaken a134742016 a143130624 ((2,3),false) (by decide +kernel) (by decide +kernel) r293)
  · exact Or.inl (branch_weaken a134742016 a168296448 ((3,0),false) (by decide +kernel) (by decide +kernel) r267)
  · exact Or.inl (branch_weaken a134742016 a134742016 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134742016 a671612928 ((3,2),false) (by decide +kernel) (by decide +kernel) r265)
  · exact Or.inl (branch_weaken a134742016 a2282225664 ((3,3),false) (by decide +kernel) (by decide +kernel) r263)
  · exact Or.inl (branch_weaken a134742016 a8724676608 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676608 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a34494480384 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494480384 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134742016 a137573695488 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a549890555904 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2148007936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false)}

def a2148007944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false)}

def a2148008064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false)}

def a2148008448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false)}

def a2148009984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false)}

def a2148016128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false)}

def a2148040704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false)}

theorem r558 : RobS (insert first (PHP 5 4)) 3 (↑a2148007936 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2148007936 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007936 a2148007938 (by decide +kernel) r428)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007936 a2148007938 ((0,0),false) (by decide +kernel) (by decide +kernel) r428)
  · exact Or.inl (branch_weaken a2148007936 a2148007944 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2148007936 a2148007968 ((0,2),false) (by decide +kernel) (by decide +kernel) r405)
  · exact Or.inl (branch_weaken a2148007936 a2148008064 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148008448 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2148007938 a2148008448 (by decide +kernel) (by decide +kernel) r428))
  · exact Or.inl (branch_weaken a2148007936 a2148009984 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009984 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2148007936 a2148016128 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2148007968 a2148016128 (by decide +kernel) (by decide +kernel) r405))
  · exact Or.inl (branch_weaken a2148007936 a2148040704 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040704 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148139008 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148007936 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007936 a2150105088 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2156396544 ((2,3),false) (by decide +kernel) (by decide +kernel) r289)
  · exact Or.inl (branch_weaken a2148007936 a2181562368 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2148007936 a2282225664 ((3,1),false) (by decide +kernel) (by decide +kernel) r263)
  · exact Or.inl (branch_weaken a2148007936 a2684878848 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878848 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2148007936 a2148007936 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007936 a10737942528 ((4,0),false) (by decide +kernel) (by decide +kernel) r270)
  · exact Or.inl (branch_weaken a2148007936 a36507746304 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507746304 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2148007936 a139586961408 ((4,2),false) (by decide +kernel) (by decide +kernel) r268)
  · exact Or.inl (branch_weaken a2148007936 a551903821824 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a136314880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false)}

def a136314888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false)}

def a136314912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,1),false)}

def a136315392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,1),false)}

def a136316928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,1),false)}

def a136323072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,1),false)}

def a136347648 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,1),false)}

theorem r559 : RobS (insert first (PHP 5 4)) 3 (↑a136314880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a136314880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136314880 a136314882 (by decide +kernel) r429)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136314880 a136314882 ((0,0),false) (by decide +kernel) (by decide +kernel) r429)
  · exact Or.inl (branch_weaken a136314880 a136314888 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a136314880 a136314912 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314912 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136315008 ((0,3),false) (by decide +kernel) (by decide +kernel) r389)
  · exact Or.inl (branch_weaken a136314880 a136315392 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a136314882 a136315392 (by decide +kernel) (by decide +kernel) r429))
  · exact Or.inl (branch_weaken a136314880 a136316928 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316928 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a136314880 a136323072 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136323072 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136347648 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a136315008 a136347648 (by decide +kernel) (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a136314880 a136445952 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445952 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a136314880 a136839168 ((2,1),false) (by decide +kernel) (by decide +kernel) r295)
  · exact Or.inl (branch_weaken a136314880 a136314880 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314880 a144703488 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703488 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a136314880 a169869312 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a136314880 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314880 a673185792 ((3,2),false) (by decide +kernel) (by decide +kernel) r264)
  · exact Or.inl (branch_weaken a136314880 a2283798528 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798528 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a8726249472 ((4,0),false) (by decide +kernel) (by decide +kernel) r277)
  · exact Or.inl (branch_weaken a136314880 a34496053248 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496053248 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a136314880 a137575268352 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136314880 a549892128768 ((4,3),false) (by decide +kernel) (by decide +kernel) r272)

#print axioms r559

end RUPResearch.KernelDominance6
