import KernelDominance6Node13

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a34527510528 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false)}

def a34527510530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527510536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527510560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527510656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527511040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527512576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527518720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527543296 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527641600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528034816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528077320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34529607680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,1),false)}

def a34535899136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

theorem r224 : RobS (insert first (PHP 5 4)) 2 (↑a34527510528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34527510528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34527510528 a34527510530 (by decide +kernel) (cube_mono a34527510530 a34528037030 (by decide +kernel) r150))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34527510528 a34527510530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510530 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34527510528 a34527510536 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510536 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a34527510528 a34527510560 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510560 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34527510528 a34527510656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510656 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34527510528 a34527511040 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527511040 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a34527510528 a34527512576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527512576 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34527510528 a34527518720 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527518720 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a34527510528 a34527543296 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527543296 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a34527510528 a34527641600 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527641600 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34527510528 a34528034816 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34528034816 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34527510528 a34529607680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34529607680 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34527510528 a34535899136 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34535899136 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34527510528 a34527510528 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34527510528 a34527510528 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34527510528 a585902358656 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34527510528 a174384488480 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34527510528 a43117445120 ((4,0),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a34527510528 a34527510528 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34527510528 a171966464000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171966464000 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34527510528 a584283324416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584283324416 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a9160359936 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false)}

def a9160359938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160359944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160359968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160360064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160360448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160361984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160368128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160392704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160491008 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160534274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160884224 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9162457088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a9168748544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

theorem r225 : RobS (insert first (PHP 5 4)) 2 (↑a9160359936 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9160359936 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9160359936 a9160359938 (by decide +kernel) (cube_mono a9160359938 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9160359936 a9160359938 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359938 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a9160359936 a9160359944 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359944 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9160359936 a9160359968 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359968 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9160359936 a9160360064 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160360064 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9160359936 a9160360448 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160360448 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9160359936 a9160361984 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160361984 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a9160359936 a9160368128 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160368128 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a9160359936 a9160392704 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160392704 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a9160359936 a9160491008 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160491008 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9160359936 a9160884224 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160884224 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9160359936 a9162457088 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9162457088 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9160359936 a9168748544 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9168748544 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9160359936 a9160359936 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160359936 a560132554880 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a9160359936 a9160359936 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160359936 a45735217160 ((3,3),false) (by decide +kernel) (by decide +kernel) r83)
  · exact Or.inl (branch_weaken a9160359936 a9160359936 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160359936 a43520098304 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43520098304 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a9160359936 a146599313408 ((4,2),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a9160359936 a558916173824 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558916173824 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8757706752 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false)}

def a8757706754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757707264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757708800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757714944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757739520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757837824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757881090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8758231040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8759803904 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8766095360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

theorem r226 : RobS (insert first (PHP 5 4)) 2 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8757706752 a8757706754 (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8757706752 a8757706754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a8757706752 a8757706760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8757706752 a8757706784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706784 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8757706752 a8757706880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706880 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8757706752 a8757707264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757707264 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8757706752 a8757708800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757708800 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a8757706752 a8757714944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757714944 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a8757706752 a8757739520 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757739520 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a8757706752 a8757837824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757837824 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8757706752 a8758231040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8758231040 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8757706752 a8759803904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8759803904 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8757706752 a8766095360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8766095360 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a560132554880 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a148614684704 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a43117445120 ((4,1),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a8757706752 a146196660224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146196660224 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8757706752 a558513520640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a687203155968 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,2),false),((4,3),false)}

def a687203155970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203155976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203156000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203156096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203156480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203158016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203164160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203188736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203287040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203680256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,2),false),((4,3),false)}

def a687236710400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,2),false),((4,3),false)}

def a687337373696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,2),false),((4,3),false)}

def a713107703816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r227 : RobS (insert first (PHP 5 4)) 2 (↑a687203155968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687203155968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687203155968 a687203155970 (by decide +kernel) (cube_mono a687203155970 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687203155968 a687203155970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155970 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687203155968 a687203155976 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155976 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687203155968 a687203156000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156000 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687203155968 a687203156096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156096 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687203155968 a687203156480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156480 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687203155968 a687203158016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203158016 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687203155968 a687203164160 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203164160 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687203155968 a687203188736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203188736 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687203155968 a687203287040 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203287040 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a687203155968 a687203680256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203680256 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a687203155968 a687205253120 ((2,2),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a687203155968 a687203155968 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687203155968 a687236710400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687236710400 a725891547650 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a687203155968 a687337373696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687337373696 a713107703816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713107703816) (by decide +kernel) (transport p5_42013 p4_3021 a551911719530 a713107703816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687203155968 a687740026880 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687740026880 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a687203155968 a689350639616 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689350639616 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687203155968 a713107703816 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713107703816) (by decide +kernel) (transport p5_42013 p4_3021 a551911719530 a713107703816 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687203155968 a725891547650 ((4,1),false) (by decide +kernel) (by decide +kernel) r89)
  · exact Or.inl (branch_weaken a687203155968 a687203155968 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687203155968 a687203155968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a584123940864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,1),false),((4,3),false)}

def a584123940866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,1),false),((4,3),false)}

def a584123940872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584123940896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,1),false),((4,3),false)}

def a584123940992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,1),false),((4,3),false)}

def a584123941376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,1),false),((4,3),false)}

def a584123942912 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584123949056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,1),false),((4,3),false)}

def a584123973632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124071936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,1),false),((4,3),false)}

def a584126038016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,1),false),((4,3),false)}

def a584157495296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false),((4,3),false)}

def a584660811776 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,1),false),((4,3),false)}

def a661972328480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r228 : RobS (insert first (PHP 5 4)) 2 (↑a584123940864 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a584123940864 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584123940864 a584123940866 (by decide +kernel) (cube_mono a584123940866 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584123940864 a584123940866 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123940866 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584123940864 a584123940872 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123940872 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584123940864 a584123940896 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123940896 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584123940864 a584123940992 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123940992 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584123940864 a584123941376 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123941376 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584123940864 a584123942912 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123942912 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584123940864 a584123949056 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123949056 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584123940864 a584123973632 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123973632 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584123940864 a584124071936 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584124071936 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a584123940864 a584124465152 ((2,1),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a584123940864 a584126038016 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584126038016 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a584123940864 a584123940864 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584123940864 a584157495296 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584157495296 a725891547650 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a584123940864 a584258158592 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584258158592 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a584123940864 a584660811776 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584660811776 a661972328480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584123940864 a586271424512 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586271424512 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a584123940864 a661972328480 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a584123940864 a584123940864 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584123940864 a725891547650 ((4,2),false) (by decide +kernel) (by decide +kernel) r89)
  · exact Or.inl (branch_weaken a584123940864 a584123940864 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558354137088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false),((4,3),false)}

def a558354137090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354137096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354137120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354137216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354137600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354139136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354145280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354169856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354661376 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,0),false),((4,3),false)}

def a558356234240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,0),false),((4,3),false)}

def a558488354816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558891008000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r229 : RobS (insert first (PHP 5 4)) 2 (↑a558354137088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558354137088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558354137088 a558354137090 (by decide +kernel) (cube_mono a558354137090 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558354137088 a558354137090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137090 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558354137088 a558354137096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137096 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558354137088 a558354137120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137120 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558354137088 a558354137216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137216 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558354137088 a558354137600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137600 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558354137088 a558354139136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354139136 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558354137088 a558354145280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354145280 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558354137088 a558354169856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354169856 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558354137088 a558354268160 ((2,0),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a558354137088 a558354661376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354661376 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a558354137088 a558356234240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558356234240 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a558354137088 a558354137088 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354137088 a558387691520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558387691520 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a558354137088 a558488354816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558488354816 a713107703816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713107703816) (by decide +kernel) (transport p5_42013 p4_3021 a551911719530 a713107703816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558354137088 a558891008000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558891008000 a661972328480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558354137088 a560501620736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560501620736 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a558354137088 a558354137088 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354137088 a661972328480 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558354137088 a713107703816 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713107703816) (by decide +kernel) (transport p5_42013 p4_3021 a551911719530 a713107703816 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558354137088 a558354137088 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a34904997888 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,1),false)}

def a34904997896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904997920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904998016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904998400 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904999936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a34905006080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,2),false),((4,1),false)}

def a34905030656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,2),false),((4,1),false)}

def a34905128960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((4,1),false)}

def a34905522176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a34907095040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,1),false)}

def a34938552320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false),((4,1),false)}

def a37052481536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a43494932480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,0),false),((4,1),false)}

theorem r230 : RobS (insert first (PHP 5 4)) 2 (↑a34904997888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34904997888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34904997888 a34904997890 (by decide +kernel) r39)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34904997888 a34904997890 ((0,0),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a34904997888 a34904997896 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34904997896 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a34904997888 a34904997920 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34904997920 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34904997888 a34904998016 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34904998016 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34904997888 a34904998400 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34904997890 a34904998400 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a34904997888 a34904999936 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34904999936 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a34904997888 a34905006080 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34905006080 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34904997888 a34905030656 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34905030656 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34102 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34904997888 a34905128960 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34905128960 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34904997888 a34905522176 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34905522176 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34904997888 a34907095040 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34907095040 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a34904997888 a34904997888 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34904997888 a34938552320 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34938552320 a37153671176 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a34904997888 a35039215616 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35039215616 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a34904997888 a34904997888 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34904997888 a37052481536 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481536 a37153671176 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a34904997888 a43494932480 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43494932480 a661972328480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34904997888 a34904997888 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34904997888 a172343951360 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172343951360 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34904997888 a584660811776 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584660811776 a661972328480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a9135194112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,0),false)}

def a9135194114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135196160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135202304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135226880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135325184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135718400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9137291264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a9269411840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a11282677760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r231 : RobS (insert first (PHP 5 4)) 2 (↑a9135194112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9135194112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9135194112 a9135194114 (by decide +kernel) (cube_mono a9135194114 a9171436034 (by decide +kernel) r111))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9135194112 a9135194114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194114 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9135194112 a9135194120 ((0,1),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a9135194112 a9135194144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194144 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9135194112 a9135194240 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194240 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9135194112 a9135194624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194624 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9135194112 a9135196160 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9135194120 a9135196160 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a9135194112 a9135202304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135202304 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9135194112 a9135226880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135226880 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34102 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9135194112 a9135325184 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135325184 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9135194112 a9135718400 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135718400 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9135194112 a9137291264 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9137291264 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9135194112 a9135194112 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194112 a9168748544 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9168748544 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9135194112 a9269411840 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9269411840 a11433804290 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a9135194112 a9135194112 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194112 a11282677760 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a11282677760 a11433804290 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a9135194112 a9135194112 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194112 a43494932480 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43494932480 a661972328480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9135194112 a146574147584 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146574147584 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9135194112 a558891008000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558891008000 a661972328480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2692743168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false)}

def a2692743170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((3,3),false)}

def a2692743176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((3,3),false)}

def a2692743200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2692743296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false),((3,3),false)}

def a2692743680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,2),false),((3,3),false)}

def a2692745216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,2),false),((3,3),false)}

def a2692751360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2692775936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,2),false),((3,3),false)}

def a2692874240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((3,3),false)}

def a2693267456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((3,3),false)}

theorem r232 : RobS (insert first (PHP 5 4)) 2 (↑a2692743168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2692743168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2692743168 a2692743170 (by decide +kernel) (cube_mono a2692743170 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2692743168 a2692743170 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743170 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a2692743168 a2692743176 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743176 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a2692743168 a2692743200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743200 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a2692743168 a2692743296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743296 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a2692743168 a2692743680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743680 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a2692743168 a2692745216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692745216 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a2692743168 a2692751360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692751360 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a2692743168 a2692775936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692775936 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a2692743168 a2692874240 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692874240 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2692743168 a2693267456 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2693267456 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2692743168 a2694840320 ((2,2),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a2692743168 a2692743168 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2692743168 a37153671176 ((3,0),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a2692743168 a11433804290 ((3,1),false) (by decide +kernel) (by decide +kernel) r91)
  · exact Or.inl (branch_weaken a2692743168 a2692743168 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2692743168 a2692743168 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2692743168 a11282677760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a11282677760 a11433804290 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a2692743168 a37052481536 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481536 a37153671176 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a2692743168 a140131696640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140131696640 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2692743168 a552448557056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552448557056 a552448589930 (by decide +kernel) r116))

def a2290089984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false)}

def a2290089986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290089992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290090016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290090112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290090496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290092032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290098176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290122752 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290221056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((3,3),false)}

def a2292187136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((3,3),false)}

def a10880024576 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a139729043456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a140033138720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r233 : RobS (insert first (PHP 5 4)) 2 (↑a2290089984 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2290089984 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2290089984 a2290089986 (by decide +kernel) (cube_mono a2290089986 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2290089984 a2290089986 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089986 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2290089984 a2290089992 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089992 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2290089984 a2290090016 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090016 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2290089984 a2290090112 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090112 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a2290089984 a2290090496 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090496 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a2290089984 a2290092032 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290092032 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a2290089984 a2290098176 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290098176 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a2290089984 a2290122752 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290122752 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2290089984 a2290221056 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290221056 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2290089984 a2290614272 ((2,1),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a2290089984 a2292187136 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2292187136 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a140033138720 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a11433804290 ((3,2),false) (by decide +kernel) (by decide +kernel) r91)
  · exact Or.inl (branch_weaken a2290089984 a2290089984 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290089984 a10880024576 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10880024576 a11433804290 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a2290089984 a36649828352 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36649828352 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2290089984 a139729043456 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139729043456 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2290089984 a552045903872 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552045903872 a552045936746 (by decide +kernel) r117))

def a2189426688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false)}

def a2189426690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189426696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189426720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189426816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189427200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189428736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189434880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189459456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189950976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((3,3),false)}

def a2191523840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((3,3),false)}

def a36549165056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a139628380160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,2),false)}

theorem r234 : RobS (insert first (PHP 5 4)) 2 (↑a2189426688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2189426688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2189426688 a2189426690 (by decide +kernel) (cube_mono a2189426690 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2189426688 a2189426690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426690 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2189426688 a2189426696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426696 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2189426688 a2189426720 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426720 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2189426688 a2189426816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426816 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a2189426688 a2189427200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189427200 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a2189426688 a2189428736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189428736 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a2189426688 a2189434880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189434880 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a2189426688 a2189459456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189459456 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2189426688 a2189557760 ((2,0),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a2189426688 a2189950976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189950976 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2189426688 a2191523840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2191523840 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a140033138720 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2189426688 a37153671176 ((3,2),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a2189426688 a2189426688 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189426688 a10779361280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10779361280 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2189426688 a36549165056 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36549165056 a37153671176 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a2189426688 a139628380160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139628380160 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2189426688 a551945240576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551945240576 a551945273450 (by decide +kernel) r118))

def a137581559808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,2),false)}

def a137581559816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581560320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581561856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581568000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581592576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581690880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137582084096 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137583656960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137615114240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a146171494400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false),((4,2),false)}

theorem r235 : RobS (insert first (PHP 5 4)) 2 (↑a137581559808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137581559808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137581559808 a137581559810 (by decide +kernel) r41)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137581559808 a137581559810 ((0,0),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a137581559808 a137581559816 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559816 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137581559808 a137581559840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559840 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137581559808 a137581559936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559936 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581560320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137581559810 a137581560320 (by decide +kernel) (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a137581559808 a137581561856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581561856 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137581559808 a137581568000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581568000 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137581559808 a137581592576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581592576 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34102 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581690880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581690880 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137581559808 a137582084096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137582084096 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137581559808 a137583656960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137583656960 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a137615114240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137615114240 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a138118430720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138118430720 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137581559808 a139729043456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139729043456 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a146171494400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146171494400 a713107703816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713107703816) (by decide +kernel) (transport p5_42013 p4_3021 a551911719530 a713107703816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a171941298176 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171941298176 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a687337373696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687337373696 a713107703816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713107703816) (by decide +kernel) (transport p5_42013 p4_3021 a551911719530 a713107703816 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137480896512 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,2),false)}

def a137480896514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480897024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480898560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480904704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480929280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,0),false),((4,2),false)}

def a137481027584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137481420800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137482993664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a171840634880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false),((4,2),false)}

theorem r236 : RobS (insert first (PHP 5 4)) 2 (↑a137480896512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137480896512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137480896512 a137480896514 (by decide +kernel) (cube_mono a137480896514 a146073518594 (by decide +kernel) r97))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137480896512 a137480896514 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896514 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137480896512 a137480896520 ((0,1),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a137480896512 a137480896544 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896544 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137480896512 a137480896640 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896640 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a137480897024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480897024 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137480896512 a137480898560 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137480896520 a137480898560 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a137480896512 a137480904704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480904704 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137480896512 a137480929280 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480929280 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34102 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a137481027584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481027584 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137480896512 a137481420800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481420800 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137480896512 a137482993664 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137482993664 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a137615114240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137615114240 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a138017767424 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138017767424 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137480896512 a139628380160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139628380160 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a146070831104 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146070831104 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137480896512 a171840634880 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171840634880 a725891547650 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a687236710400 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687236710400 a725891547650 (by decide +kernel) r89))

def a8732540928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false)}

def a8732540930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732540936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732541056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732541440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732542976 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732549120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732573696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732672000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a8733065216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a8734638080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((4,0),false)}

theorem r237 : RobS (insert first (PHP 5 4)) 2 (↑a8732540928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8732540928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8732540928 a8732540930 (by decide +kernel) (cube_mono a8732540930 a8768782850 (by decide +kernel) r112))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8732540928 a8732540930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540930 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8732540928 a8732540936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540936 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8732540928 a8732540960 ((0,2),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a8732540928 a8732541056 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732541056 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8732540928 a8732541440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732541440 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8732540928 a8732542976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732542976 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8732540928 a8732549120 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8732540960 a8732549120 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a8732540928 a8732573696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732573696 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34102 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8732540928 a8732672000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732672000 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8732540928 a8733065216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8733065216 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8732540928 a8734638080 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8734638080 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8732540928 a8732540928 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540928 a8766095360 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8766095360 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8732540928 a8732540928 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540928 a9269411840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9269411840 a11433804290 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a8732540928 a10880024576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10880024576 a11433804290 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a8732540928 a8732540928 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540928 a43092279296 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43092279296 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8732540928 a146171494400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146171494400 a713107703816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713107703816) (by decide +kernel) (transport p5_42013 p4_3021 a551911719530 a713107703816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8732540928 a558488354816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558488354816 a713107703816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713107703816) (by decide +kernel) (transport p5_42013 p4_3021 a551911719530 a713107703816 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34401681408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false)}

def a34401681410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401681416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401681536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401681920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401683456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401689600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401714176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401812480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,1),false)}

def a34402205696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((4,1),false)}

def a34403778560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((4,1),false)}

theorem r238 : RobS (insert first (PHP 5 4)) 2 (↑a34401681408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34401681408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34401681408 a34401681410 (by decide +kernel) (cube_mono a34401681410 a42994303490 (by decide +kernel) r100))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34401681408 a34401681410 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401681410 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34401681408 a34401681416 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401681416 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34401681408 a34401681440 ((0,2),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a34401681408 a34401681536 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401681536 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34401681408 a34401681920 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401681920 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34401681408 a34401683456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401683456 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34401681408 a34401689600 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34401681440 a34401689600 (by decide +kernel) (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a34401681408 a34401714176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401714176 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34102 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34401681408 a34401812480 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401812480 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34401681408 a34402205696 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34402205696 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34401681408 a34403778560 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34403778560 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34401681408 a34401681408 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34401681408 a34401681408 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34401681408 a34535899136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34535899136 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34401681408 a34938552320 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34938552320 a37153671176 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a34401681408 a36549165056 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36549165056 a37153671176 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a34401681408 a42991616000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42991616000 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34401681408 a34401681408 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34401681408 a171840634880 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171840634880 a725891547650 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a34401681408 a584157495296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584157495296 a725891547650 (by decide +kernel) r89))

def a687196864512 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,2),false),((4,3),false)}

def a687196864514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196864520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196864544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196864640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196865024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196866560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196872704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196897280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196995584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,2),false),((4,3),false)}

def a687197388800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,2),false),((4,3),false)}

def a687230418944 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,2),false),((4,3),false)}

def a687331082240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,2),false),((4,3),false)}

def a713101412360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r239 : RobS (insert first (PHP 5 4)) 2 (↑a687196864512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687196864512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687196864512 a687196864514 (by decide +kernel) (cube_mono a687196864514 a687733743770 (by decide +kernel) r129))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687196864512 a687196864514 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864514 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687196864512 a687196864520 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864520 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687196864512 a687196864544 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864544 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687196864512 a687196864640 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864640 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687196864512 a687196865024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196865024 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687196864512 a687196866560 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196866560 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687196864512 a687196872704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196872704 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687196864512 a687196897280 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196897280 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687196864512 a687196995584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196995584 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687196864512 a687197388800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687197388800 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687196864512 a687196864512 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687196864512 a687205253120 ((2,3),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a687196864512 a687230418944 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687230418944 a725885256194 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a687196864512 a687331082240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687331082240 a713101412360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713101412360) (by decide +kernel) (transport p5_42013 p4_2031 a551911719530 a713101412360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687196864512 a687733735424 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687733735424 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687196864512 a689344348160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689344348160 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687196864512 a713101412360 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713101412360) (by decide +kernel) (transport p5_42013 p4_2031 a551911719530 a713101412360 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687196864512 a725885256194 ((4,1),false) (by decide +kernel) (by decide +kernel) r93)
  · exact Or.inl (branch_weaken a687196864512 a687196864512 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687196864512 a687196864512 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r239

end RUPResearch.KernelDominance6
