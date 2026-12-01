import KernelDominance9Node1

namespace RUPResearch.KernelDominance9

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a655362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false)}

def a655394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,1),false)}

def a655490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,1),false)}

def a655874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false)}

def a657410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,1),false)}

def a663554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,1),false)}

def a688130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,1),false)}

def a537526274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,2),false)}

def a2148139010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,3),false)}

def a11425939970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a34360393730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,1),false)}

def a137439608834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,2),false)}

def a137985925154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a549756469250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,3),false)}

theorem r32 : RobS (insert first (PHP 5 4)) 2 (↑a655362 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a655362 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655362 a655370 (by decide +kernel) r2)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655362 a655362 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a655370 ((0,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a655362 a655394 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655394 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655490 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655490 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655874 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655874 a11425939970 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425939970) (by decide +kernel) (transport p5_32014 p4_1320 a551911719530 a11425939970 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a657410 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a657410 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a663554 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663554 a137985925154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a688130 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688130 a551910277250 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a655362 a655362 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a655362 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a551910277250 ((2,2),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a655362 a137985925154 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655362 a34209794 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a655362 a134873090 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a537526274 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537526274) (by decide +kernel) (transport p5_20314 p4_0123 a2097674 a537526274 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a655362 a2148139010 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139010 a551910277250 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a655362 a8590589954 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a655362 a34360393730 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360393730) (by decide +kernel) (transport p5_20413 p4_0123 a524810 a34360393730 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a655362 a137439608834 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608834 a137985925154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a549756469250 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469250 a551910277250 (by decide +kernel) r16))

def a131082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false)}

def a133130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false)}

def a139274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false)}

def a163850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false)}

def a2228234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,2),false)}

def a8519690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,3),false)}

def a33685514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,0),false)}

def a134348810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,1),false)}

def a537001994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,2),false)}

def a8590065674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,0),false)}

def a8623663370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a34359869450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,1),false)}

def a34504837130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137439084554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,2),false)}

def a137978060954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a549755944970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,3),false)}

theorem r33 : RobS (insert first (PHP 5 4)) 2 (↑a131082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131082 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131082 a131082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a131082 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a551911850090 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a131082 a137978060954 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a131082 a131594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1320 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a133130 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a139274 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a163850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a131082 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a655370 ((2,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a131082 a2228234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228234 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a8519690 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8519690) (by decide +kernel) (transport p5_02134 p4_0132 a8714 a8519690 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a131082 a33685514 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a131082 a134348810 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a537001994 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537001994) (by decide +kernel) (transport p5_02314 p4_0123 a2097674 a537001994 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a131082 a2147614730 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a8590065674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a131082 a34359869450 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359869450) (by decide +kernel) (transport p5_02413 p4_0123 a524810 a34359869450 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a131082 a137439084554 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a549755944970 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8589934602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false)}

def a8589935114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,0),false)}

def a8589936650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,0),false)}

def a8589942794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,0),false)}

def a8589967370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,0),false)}

def a8592031754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,0),false)}

def a8598323210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,0),false)}

def a8623489034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,0),false)}

def a8724152330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,0),false)}

def a9126805514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,0),false)}

def a10737418250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,0),false)}

def a42949672970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,1),false)}

def a146028888074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,2),false)}

def a146567864474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a558345748490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,3),false)}

def a560501653610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r34 : RobS (insert first (PHP 5 4)) 2 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934602 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0213 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a560501653610 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0213 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8589934602 a146567864474 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8589934602 a8589935114 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8634565130) (by decide +kernel) (transport p5_20134 p4_1230 a551911719530 a8634565130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8589936650 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8589942794 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8589967370 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0213 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8590065674 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a8589934602 a8590458890 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a8592031754 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8598323210 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8598323210) (by decide +kernel) (transport p5_04213 p4_0132 a2097674 a8598323210 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589934602 a8623489034 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10324 p4_0132 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a8589934602 a8724152330 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a713099315210 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8589934602 a9126805514 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9126805514) (by decide +kernel) (transport p5_04312 p4_0123 a2097674 a9126805514 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589934602 a10737418250 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418250 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0213 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a42949672970 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949672970) (by decide +kernel) (transport p5_04123 p4_0123 a2570 a42949672970 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a8589934602 a146028888074 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888074 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a558345748490 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0213 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137439084552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,2),false)}

def a137439084584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,2),false)}

def a137439084680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,2),false)}

def a137439085064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((4,2),false)}

def a137439086600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((4,2),false)}

def a137439092744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,2),false)}

def a137439117320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137441181704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,2),false)}

def a137447473160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,2),false)}

def a137472638984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((4,2),false)}

def a137975955464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,2),false)}

def a146029019144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false),((4,2),false)}

def a146062574249 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a171798822920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false),((4,2),false)}

def a687194898440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,2),false),((4,3),false)}

def a725883159050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r35 : RobS (insert first (PHP 5 4)) 2 (↑a137439084552 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439084552 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439084552 a137439084554 (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439084552 a137439084554 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a137439084584 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084584 a146062574249 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a8624145065 a146062574249 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a137439084552 a137439084680 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084680 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137439085064 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439085064 a146062574249 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a8624145065 a146062574249 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a137439084552 a137439086600 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439086600 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137439084552 a137439092744 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092744 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137439117320 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a549789376520 a137439117320 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a137439608840 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608840 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137441181704 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181704 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137447473160 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137447473160) (by decide +kernel) (transport p5_20413 p4_0312 a8396810 a137447473160 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137439084552 a137472638984 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638984 a146062574249 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a8624145065 a146062574249 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a137439084552 a137573302280 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302280 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137439084552 a137975955464 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137975955464) (by decide +kernel) (transport p5_34201 p4_2013 a537395714 a137975955464 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a137439084552 a139586568200 ((3,3),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a137439084552 a146029019144 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019144 a146062574249 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a8624145065 a146062574249 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a137439084552 a171798822920 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798822920) (by decide +kernel) (transport p5_40213 p4_1203 a2097674 a171798822920 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a687194898440 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898440 a725883159050 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159050) (by decide +kernel) (transport p5_40123 p4_1230 a551911719530 a725883159050 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549757911048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,3),false)}

def a549757911050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,3),false)}

def a549757911080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,3),false)}

def a549757911176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,3),false)}

def a549757911560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((4,3),false)}

def a549757913096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757919240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757943816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758042120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,3),false)}

def a549766299656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,3),false)}

def a549791465480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549892128776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a550294781960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a558347845640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,3),false)}

def a584117649416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false),((4,3),false)}

def a661963939880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a687196864520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,2),false),((4,3),false)}

def a687733743770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r36 : RobS (insert first (PHP 5 4)) 2 (↑a549757911048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549757911048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757911048 a549757911050 (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757911048 a549757911050 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911048 a549757911080 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911080 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911176 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911176 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04132 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911560 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549757913090 a549757911560 (by decide +kernel) (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a549757911048 a549757913096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757913096 a713101412360 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a552044494976 a713101412360 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a549757911048 a549757919240 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919240 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04132 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757943816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943816 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549758042120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042120 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a549757911048 a549758435336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435336 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911048 a549766299656 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a549766299656) (by decide +kernel) (transport p5_24013 p4_3210 a2097674 a549766299656 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549757911048 a549791465480 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a139586568200 a549791465480 (by decide +kernel) (by decide +kernel) r3))
  · exact Or.inl (branch_weaken a549757911048 a549892128776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128776 a713101412360 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a552044494976 a713101412360 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a549757911048 a550294781960 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550294781960) (by decide +kernel) (transport p5_23041 p4_2130 a537395714 a550294781960 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a549757911048 a551905394696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394696 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a558347845640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845640 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40132 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a584117649416 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584117649416) (by decide +kernel) (transport p5_40213 p4_1320 a2097674 a584117649416 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549757911048 a687196864520 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864520 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04132 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2148007938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false)}

def a2148007970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,3),false)}

def a2148008066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,3),false)}

def a2148008450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,3),false)}

def a2148009986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,3),false)}

def a2148016130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,3),false)}

def a2148040706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,3),false)}

def a2150105090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,3),false)}

def a2156396546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,3),false)}

def a2181562370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,3),false)}

def a2282225666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,3),false)}

def a2684878850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false)}

def a10737942530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a36507746306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,1),false)}

def a36641966246 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a551903821826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,3),false)}

theorem r37 : RobS (insert first (PHP 5 4)) 2 (↑a2148007938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2148007938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007938 a2148007946 (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a2148007946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148007970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007970 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148008066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008066 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03142 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148008450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008450 a11425939970 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425939970) (by decide +kernel) (transport p5_32014 p4_1320 a551911719530 a11425939970 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148009986 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009986 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03142 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148016130 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549757913090 a2148016130 (by decide +kernel) (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a2148007938 a2148040706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040706 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148139010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139010 a551910277250 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a2150105090 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105090 a551910277250 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a2148007938 a2156396546 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a2156396546) (by decide +kernel) (transport p5_23014 p4_3102 a2097674 a2156396546 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2148007938 a2181562370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562370 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30142 p4_0321 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2282225666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225666 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03142 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2684878850 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2684878850) (by decide +kernel) (transport p5_30214 p4_3201 a8396810 a2684878850 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a10737942530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942530 a11425939970 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425939970) (by decide +kernel) (transport p5_32014 p4_1320 a551911719530 a11425939970 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a36507746306 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507746306) (by decide +kernel) (transport p5_42031 p4_1032 a537395714 a36507746306 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2148007938 a139586961410 ((4,2),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a2148007938 a551903821826 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821826 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8592031752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false)}

def a8592031784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,0),false)}

def a8592031880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,0),false)}

def a8592032264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((4,0),false)}

def a8592033800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((4,0),false)}

def a8592039944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,0),false)}

def a8592064520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592162824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,0),false)}

def a8600420360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,0),false)}

def a8625586184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,0),false)}

def a8625717929 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8726249480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a9128902664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,0),false)}

def a42951770120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,1),false)}

def a146030985224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,2),false)}

theorem r38 : RobS (insert first (PHP 5 4)) 2 (↑a8592031752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8592031752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592031752 a8592031754 (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592031752 a8592031754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a8592031784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031784 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8592031752 a8592031880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031880 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592032264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592032264 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8592031752 a8592033800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033800 a713101412360 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a552044494976 a713101412360 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8592031752 a8592039944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039944 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592064520 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a549789376520 a8592064520 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a8592031752 a8592162824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162824 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8592031752 a8592556040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556040 a8634565130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8634565130) (by decide +kernel) (transport p5_20134 p4_1230 a551911719530 a8634565130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a8600420360 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8600420360) (by decide +kernel) (transport p5_24013 p4_2301 a8396810 a8600420360 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a8592031752 a8625586184 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586184 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8592031752 a8726249480 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249480 a713101412360 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a552044494976 a713101412360 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8592031752 a9128902664 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9128902664) (by decide +kernel) (transport p5_23401 p4_2013 a537395714 a9128902664 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8592031752 a10739515400 ((3,3),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a42951770120 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42951770120) (by decide +kernel) (transport p5_40213 p4_1023 a2097674 a42951770120 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8592031752 a146030985224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985224 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04132 p4_0312 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a558347845640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845640 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40132 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549755944968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,3),false)}

def a549755945000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,3),false)}

def a549755945096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,3),false)}

def a549755945480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((4,3),false)}

def a549755947016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((4,3),false)}

def a549755953160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755977736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,3),false)}

def a549764333576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,3),false)}

def a549789499400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((4,3),false)}

def a550292815880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a558345879560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false),((4,3),false)}

def a558379434665 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a584115683336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false),((4,3),false)}

theorem r39 : RobS (insert first (PHP 5 4)) 2 (↑a549755944968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755944968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755944968 a549755944970 (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755944968 a549755944970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944968 a549755945000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945000 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02143 p4_0213 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549755945096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945096 a558379434665 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a8624145065 a558379434665 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a549755944968 a549755945480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945480 a558379434665 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a8624145065 a558379434665 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a549755944968 a549755947016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947016 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549755944968 a549755953160 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2147622920 a549755953160 (by decide +kernel) (by decide +kernel) r6))
  · exact Or.inl (branch_weaken a549755944968 a549755977736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977736 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944968 a549756469256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469256 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a549755944968 a549758042120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042120 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a549755944968 a549764333576 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a549764333576) (by decide +kernel) (transport p5_24013 p4_3012 a2097674 a549764333576 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755944968 a549789499400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499400 a558379434665 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a8624145065 a558379434665 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a549755944968 a549890162696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162696 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549755944968 a550292815880 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550292815880) (by decide +kernel) (transport p5_20341 p4_0123 a2149582850 a550292815880 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a549755944968 a551903428616 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428616 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a558345879560 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879560 a558379434665 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a8624145065 a558379434665 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a549755944968 a584115683336 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115683336) (by decide +kernel) (transport p5_40213 p4_1302 a2097674 a584115683336 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755944968 a687194898440 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898440 a725883159050 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159050) (by decide +kernel) (transport p5_40123 p4_1230 a551911719530 a725883159050 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549756338178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,3),false)}

def a549756338210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,3),false)}

def a549756338306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,3),false)}

def a549756338690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((4,3),false)}

def a549756340226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,3),false)}

def a549756346370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756370946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,3),false)}

def a549758435330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((4,3),false)}

def a549764726786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((4,3),false)}

def a549789892610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549890555906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a550293209090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a558346272770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a558390379010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a584116076546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false),((4,3),false)}

def a584250296486 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a687195291650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r40 : RobS (insert first (PHP 5 4)) 2 (↑a549756338178 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549756338178 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338178 a549756338186 (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338178 a549756338186 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338210 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338210 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338306 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338306 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04132 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338690 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338690 a558390379010 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a558390379010) (by decide +kernel) (transport p5_24013 p4_3210 a551911719530 a558390379010 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756340226 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04132 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756346370 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2149582850 a549756346370 (by decide +kernel) (by decide +kernel) r7))
  · exact Or.inl (branch_weaken a549756338178 a549756370946 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370946 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756469250 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469250 a551910277250 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338178 a549758435330 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435330 a551910277250 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a549756338178 a549764726786 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a549764726786) (by decide +kernel) (transport p5_24013 p4_3102 a2097674 a549764726786 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549756338178 a549789892610 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a558390379010) (by decide +kernel) (transport p5_24013 p4_3210 a551911719530 a558390379010 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549890555906 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555906 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04132 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a550293209090 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550293209090) (by decide +kernel) (transport p5_02341 p4_0123 a2149582850 a550293209090 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a549756338178 a551903821826 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821826 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a558346272770 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272770 a713099315210 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a549756338178 a584116076546 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584116076546) (by decide +kernel) (transport p5_42013 p4_1302 a2097674 a584116076546 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549756338178 a687195291650 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291650 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a139272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false)}

def a139304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false)}

def a139400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,0),false)}

def a139784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,0),false)}

def a141320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false)}

def a172040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false)}

def a2236424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,2),false)}

def a8527880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false)}

def a33693704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false)}

def a134357000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,1),false)}

def a537010184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,2),false)}

def a8590073864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,0),false)}

def a8623628969 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false)}

def a34359877640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,1),false)}

theorem r41 : RobS (insert first (PHP 5 4)) 2 (↑a139272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139272 a139274 (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139272 a139274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a139272 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a139304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139304 a8623628969 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a139272 a139400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139400 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a139784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139784 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a141320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a141320 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a139272 a139272 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a172040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a172040 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a139272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a663560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a663560 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a2236424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2236424 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a8527880 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8527880) (by decide +kernel) (transport p5_20134 p4_0312 a8396810 a8527880 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a139272 a33693704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623628969 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a139272 a134357000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134357000 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a537010184 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537010184) (by decide +kernel) (transport p5_13204 p4_2013 a537395714 a537010184 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a139272 a2147622920 ((3,3),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a139272 a8590073864 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073864 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a139272 a34359877640 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359877640) (by decide +kernel) (transport p5_04213 p4_1023 a537395714 a34359877640 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a139272 a137439092744 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092744 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139272 a549755953160 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2147622920 a549755953160 (by decide +kernel) (by decide +kernel) r6))

def a2088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false)}

def a2600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false)}

def a34856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,3),false)}

def a133160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false)}

def a2099240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,2),false)}

def a8390696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,3),false)}

def a33556520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,0),false)}

def a536873000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,2),false)}

def a2147485736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,3),false)}

def a8589936680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,0),false)}

def a34359740456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,1),false)}

def a137438955560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,2),false)}

def a137977961000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a549755815976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,3),false)}

def a551911721066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r42 : RobS (insert first (PHP 5 4)) 2 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2088 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2088 a551911721066 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2088 a2088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a8623622825 ((0,3),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a2088 a2600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2600 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10324 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2088 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a10280 ((1,2),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a2088 a34856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34856 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a133160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133160 a8623622825 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a2088 a526376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a713099315240 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277256 a713099315240 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a2088 a2099240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099240 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10324 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a8390696 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8390696) (by decide +kernel) (transport p5_01234 p4_1230 a2097674 a8390696 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2088 a33556520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556520 a8623622825 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a2088 a134219816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a713099315240 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277256 a713099315240 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a2088 a536873000 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a536873000) (by decide +kernel) (transport p5_01324 p4_1203 a524810 a536873000 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2088 a2147485736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485736 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a8589936680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936680 a8623622825 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a2088 a34359740456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740456) (by decide +kernel) (transport p5_01423 p4_1203 a131594 a34359740456 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2088 a137438955560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955560 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10324 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a549755815976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815976 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false)}

def a10250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false)}

def a34826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,3),false)}

def a2099210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false)}

def a8390666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false)}

def a33556490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,0),false)}

def a134219786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,1),false)}

def a536872970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false)}

def a2147485706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,3),false)}

def a34359740426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,1),false)}

def a137438955530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,2),false)}

def a137977931930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a549755815946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,3),false)}

theorem r43 : RobS (insert first (PHP 5 4)) 2 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2058 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2058 a2058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a2058 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a551911721066 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2058 a137977931930 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2058 a2570 ((1,0),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a2058 a2058 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a10250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10250 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a34826 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34826 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a133130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a526346 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2058 a2099210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a8390666 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8390666) (by decide +kernel) (transport p5_01234 p4_1032 a2097674 a8390666 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2058 a33556490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30142 p4_0321 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a134219786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a713099315210 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2058 a536872970 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a536872970) (by decide +kernel) (transport p5_01324 p4_1023 a2097674 a536872970 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2058 a2147485706 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a8589936650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2058 a34359740426 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740426) (by decide +kernel) (transport p5_01423 p4_1023 a131594 a34359740426 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2058 a137438955530 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a549755815946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2147491848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false)}

def a2147491850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,3),false)}

def a2147491880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,3),false)}

def a2147491976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147492360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,3),false)}

def a2147493896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,3),false)}

def a2147524616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,3),false)}

def a2148016136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,3),false)}

def a2155880456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,3),false)}

def a2181046280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false)}

def a2281709576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,3),false)}

def a2684362760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((3,3),false)}

def a10737426440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,0),false)}

def a36507230216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,1),false)}

def a36642006536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a139586445320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,2),false)}

def a551903305736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,3),false)}

def a551911713416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

def a551911727210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r44 : RobS (insert first (PHP 5 4)) 2 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147491848 a2147491850 (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01243 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147491848 a2147491850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01243 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147491880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491880 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01243 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2147491976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491976 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2147492360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492360 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2147493896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493896 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147524616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147524616 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01243 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2147622920 ((2,0),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a2147491848 a2148016136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148016136 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13042 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2149589000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03142 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2155880456 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a2155880456) (by decide +kernel) (transport p5_23014 p4_3120 a537395714 a2155880456 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147491848 a2181046280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551910277256 a140024750120 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a2147491848 a2281709576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13042 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2684362760 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2684362760) (by decide +kernel) (transport p5_31024 p4_2310 a2097674 a2684362760 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a10737426440 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a549789376520 a10737426440 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a2147491848 a36507230216 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507230216) (by decide +kernel) (transport p5_04132 p4_1230 a537395714 a36507230216 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147491848 a139586445320 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445320 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03142 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a551903305736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305736 a551911727210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911727210) (by decide +kernel) (transport p5_01243 p4_2013 a551911719530 a551911727210 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2099202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false)}

def a2099234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false)}

def a2099330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false)}

def a2099714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false)}

def a2107394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false)}

def a2131970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false)}

def a2230274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false)}

def a2623490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false)}

def a10487810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false)}

def a35653634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false)}

def a136316930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false)}

def a538970114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false)}

def a8592033794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false)}

def a8625760514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a34361837570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false)}

def a137441052674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false)}

def a137977960994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r45 : RobS (insert first (PHP 5 4)) 2 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099202 a2099210 (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099202 a2099202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10324 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099330 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099714 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10324 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2107394 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01324 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10324 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623490 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a10487810) (by decide +kernel) (transport p5_20134 p4_2301 a8396810 a10487810 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a2099202 a35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653634 a8625760514 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8624145065 a8625760514 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2099202 a136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a538970114) (by decide +kernel) (transport p5_23014 p4_2013 a537395714 a538970114 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2099202 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a2099202 a8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033794 a8625760514 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8624145065 a8625760514 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2099202 a34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361837570) (by decide +kernel) (transport p5_14023 p4_1023 a537395714 a34361837570 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2099202 a137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10324 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) r11)

def a33562632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false)}

def a33562634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false)}

def a33562664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false)}

def a33562760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false)}

def a33563144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false)}

def a33564680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false)}

def a33595400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false)}

def a34086920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false)}

def a35659784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false)}

def a41951240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false)}

def a167780360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,1),false)}

def a570433544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false)}

def a8623497224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false)}

def a34393301000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false)}

def a34528077320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137472516104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false)}

def a138011484314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

theorem r46 : RobS (insert first (PHP 5 4)) 2 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33562632 a33562634 (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33562632 a33562634 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33562664 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562664 a8623628969 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33562632 a33562760 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562760 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33563144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33563144 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13042 p4_0321 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33564680 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33564680 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33595400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13042 p4_0321 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33693704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623628969 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33562632 a34086920 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086920 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13042 p4_0321 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a35659784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a41951240 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a41951240) (by decide +kernel) (transport p5_30124 p4_0123 a2149582850 a41951240 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a167780360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13042 p4_0321 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a570433544 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a570433544) (by decide +kernel) (transport p5_31024 p4_2013 a2097674 a570433544 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a33562632 a2181046280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551910277256 a140024750120 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a33562632 a8623497224 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623628969 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33562632 a34393301000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393301000) (by decide +kernel) (transport p5_04312 p4_1023 a537395714 a34393301000 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33562632 a137472516104 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516104 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a549789376520 ((4,3),false) (by decide +kernel) (by decide +kernel) r10)

def a522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false)}

def a33290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false)}

def a8389130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,3),false)}

def a33554954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,0),false)}

def a134218250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,1),false)}

def a536871434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,2),false)}

def a2147484170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,3),false)}

def a34359738890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,1),false)}

def a137438953994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,2),false)}

def a137977930394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a549755814410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,3),false)}

theorem r47 : RobS (insert first (PHP 5 4)) 2 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a522 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a522 a522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a522 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24))
  · exact Or.inl (branch_weaken a522 a137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01324 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a522 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a2570 ((1,1),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a522 a8714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8714 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01324 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33290 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1320 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10423 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097674 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01324 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8389130) (by decide +kernel) (transport p5_01234 p4_0132 a2097674 a8389130 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a522 a33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8634565130) (by decide +kernel) (transport p5_20134 p4_1230 a551911719530 a8634565130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10432 p4_0321 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a536871434) (by decide +kernel) (transport p5_01324 p4_0123 a2097674 a536871434 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a522 a2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484170 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8634565130) (by decide +kernel) (transport p5_20134 p4_1230 a551911719530 a8634565130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359738890) (by decide +kernel) (transport p5_01423 p4_0123 a524810 a34359738890 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a522 a137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953994 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01324 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814410 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))

#print axioms r47

end RUPResearch.KernelDominance9
