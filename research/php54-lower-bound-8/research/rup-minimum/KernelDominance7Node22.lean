import KernelDominance7Node21

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a33587232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false)}

def a33587744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((3,0),false)}

def a33589280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((3,0),false)}

def a33595424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((3,0),false)}

def a33718304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,0),false)}

def a35684384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((3,0),false)}

def a2181070880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,3),false)}

def a34393325600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,1),false)}

def a137472540704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,2),false)}

theorem r352 : RobS (insert first (PHP 5 4)) 2 (↑a33587232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33587232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33587232 a33587234 (by decide +kernel) (cube_mono a33587234 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33587232 a33587234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587234 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33587232 a33587240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587240 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33587232 a33587232 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587232 a33587360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587360 a8623653545 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a33587232 a33587744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587744 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a33587232 a33589280 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33589280 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a33587232 a33595424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595424 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a33587232 a33587232 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587232 a33718304 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718304 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a33587232 a34111520 ((2,1),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a33587232 a35684384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35684384 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a33587232 a41975840 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975840 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33587232 a33587232 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587232 a167804960 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804960 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587232 a570458144 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458144 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a33587232 a2181070880 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070880 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33587232 a8623521824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521824 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a33587232 a34393325600 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393325600) (by decide +kernel) (transport p5_34012 p4_0123 a2149582850 a34393325600 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a33587232 a137472540704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472540704 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a33587232 a549789401120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401120 a551945273450 (by decide +kernel) r95))

def a536903682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false)}

def a536904194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((3,2),false)}

def a536905730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false)}

def a536911874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,2),false)}

def a537034754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((3,2),false)}

def a539000834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,2),false)}

def a2684387330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((3,3),false)}

def a9126838274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,0),false)}

def a34896642050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,1),false)}

theorem r353 : RobS (insert first (PHP 5 4)) 2 (↑a536903682 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536903682 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536903682 a536903690 (by decide +kernel) (cube_mono a536903690 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536903682 a536903682 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903682 a536903690 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903690 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536903682 a536903714 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903714 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536903682 a536903810 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903810 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a536903682 a536904194 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536904194 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536903682 a536905730 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905730 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536903682 a536911874 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536911874 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a536903682 a536903682 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903682 a537034754 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537034754 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a536903682 a537427970 ((2,1),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a536903682 a539000834 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000834 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536903682 a545292290 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292290 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536903682 a570458114 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458114 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903682 a671121410 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121410 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903682 a536903682 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903682 a2684387330 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387330 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536903682 a9126838274 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126838274 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a536903682 a34896642050 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896642050) (by decide +kernel) (transport p5_04312 p4_0123 a2149582850 a34896642050 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a536903682 a137975857154 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857154 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536903682 a550292717570 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717570 a586808328298 (by decide +kernel) r96))

def a8352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false)}

def a8864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((1,2),false)}

def a10400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((1,2),false)}

def a139424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false)}

def a532640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,1),false)}

def a33562784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,0),false)}

def a134226080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,1),false)}

def a8589942944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((4,0),false)}

def a34359746720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((4,1),false)}

def a34494490790 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,1),false)}

theorem r354 : RobS (insert first (PHP 5 4)) 2 (↑a8352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8352 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8352 a34494490790 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8352 a8623628969 ((0,1),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a8352 a8352 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8352 a8352 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8352 a8864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8864 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a8352 a10400 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10400 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a8352 a8352 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8352 a41120 ((1,3),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a8352 a139424 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139424 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a8352 a532640 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532640 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8352 a2105504 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105504 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8352 a8396960 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396960 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a8352 a33562784 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562784 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a8352 a134226080 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226080 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8352 a536879264 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879264 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a8352 a2147492000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492000 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a8352 a8589942944 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942944 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a8352 a34359746720 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359746720) (by decide +kernel) (transport p5_01423 p4_2310 a2097674 a34359746720 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8352 a137438961824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961824 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a8352 a549755822240 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822240 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))

def a8232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false)}

def a8744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,2),false)}

def a41000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((1,3),false)}

def a139304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false)}

def a8396840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,3),false)}

def a33562664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false)}

def a2147491880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,3),false)}

def a8589942824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,0),false)}

def a34359746600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,1),false)}

def a549755822120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,3),false)}

theorem r355 : RobS (insert first (PHP 5 4)) 2 (↑a8232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8232 a551911727210 (by decide +kernel) r137)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8232 a551911727210 ((0,0),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a8232 a8232 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8232 a8232 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8232 a8623628969 ((0,3),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a8232 a8744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8744 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8232 a10280 ((1,1),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a8232 a8232 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8232 a41000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41000 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8232 a139304 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139304 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a8232 a532520 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532520 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8232 a2105384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105384 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8232 a8396840 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396840 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8232 a33562664 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562664 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a8232 a134225960 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225960 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8232 a536879144 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879144 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a8232 a2147491880 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491880 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8232 a8589942824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942824 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a8232 a34359746600 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359746600) (by decide +kernel) (transport p5_04123 p4_1203 a524810 a34359746600 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a8232 a137438961704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961704 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a8232 a549755822120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822120 a551911727210 (by decide +kernel) r137))

def a8226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false)}

def a10274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((1,2),false)}

def a40994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((1,3),false)}

def a532514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,1),false)}

def a8396834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,3),false)}

def a134225954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,1),false)}

def a2147491874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,3),false)}

def a34359746594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,1),false)}

def a549755822114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,3),false)}

theorem r356 : RobS (insert first (PHP 5 4)) 2 (↑a8226 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8226 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8226 a551911727210 (by decide +kernel) r137)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8226 a8226 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8226 a551911727210 ((0,1),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a8226 a8226 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8226 a34494490790 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8226 a8738 ((1,0),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a8226 a10274 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10274 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a8226 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8226 a40994 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40994 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8226 a139298 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139298 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a8226 a532514 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532514 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a2105378 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105378 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a8396834 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396834 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8226 a33562658 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562658 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a134225954 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225954 a34494490790 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494490790) (by decide +kernel) (transport p5_01234 p4_2031 a551911719530 a34494490790 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a536879138 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879138 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a8226 a2147491874 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491874 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8226 a8589942818 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942818 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8226 a34359746594 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359746594) (by decide +kernel) (transport p5_01423 p4_2013 a2097674 a34359746594 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8226 a137438961698 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961698 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a8226 a549755822114 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822114 a551911727210 (by decide +kernel) r137))

def a549755822088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,3),false)}

def a549755822090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,3),false)}

def a549755822600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((4,3),false)}

def a549755824136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755854856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,3),false)}

def a549756346376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((4,3),false)}

def a549764210696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,3),false)}

def a549890039816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((4,3),false)}

def a551903305736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,3),false)}

def a558345756680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,3),false)}

def a584115560456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false),((4,3),false)}

def a584250336776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a687194775560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false),((4,3),false)}

theorem r357 : RobS (insert first (PHP 5 4)) 2 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755822088 a549755822090 (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) r137))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755822088 a549755822090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822088 a549755822120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822120 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549755822088 a549755822216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822216 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755822088 a549755822600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822600 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755822088 a549755824136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824136 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822088 a549755854856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755854856 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549755822088 a549755953160 ((2,0),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a549755822088 a549756346376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756346376 a584250336776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250336776) (by decide +kernel) (transport p5_14023 p4_3021 a551911719530 a584250336776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549757919240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919240 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755822088 a549764210696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210696 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755822088 a549789376520 ((3,0),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a549755822088 a549890039816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890039816 a584250336776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250336776) (by decide +kernel) (transport p5_14023 p4_3021 a551911719530 a584250336776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a550292693000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292693000 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755822088 a551903305736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305736 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755822088 a558345756680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756680 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a584115560456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115560456) (by decide +kernel) (transport p5_40123 p4_1320 a2097674 a584115560456 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755822088 a687194775560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194775560 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755822082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,3),false)}

def a549755822594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((4,3),false)}

def a549755824130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755854850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((4,3),false)}

def a549755953154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((4,3),false)}

def a549764210690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,3),false)}

def a549789376514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((4,3),false)}

def a551903305730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,3),false)}

def a584115560450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,1),false),((4,3),false)}

def a687194775554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,2),false),((4,3),false)}

theorem r358 : RobS (insert first (PHP 5 4)) 2 (↑a549755822082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755822082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755822082 a549755822090 (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) r137))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755822082 a549755822082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822082 a549755822090 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549755822082 a549755822114 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822114 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549755822082 a549755822210 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822210 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755822082 a549755822594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822594 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755822082 a549755824130 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824130 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755822082 a549755822082 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822082 a549755854850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755854850 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549755822082 a549755953154 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755953154 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a549755822082 a549756346370 ((2,1),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a549755822082 a549757919234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919234 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755822082 a549764210690 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210690 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755822082 a549789376514 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789376514 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a549755822082 a549890039810 ((3,1),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a549755822082 a550292692994 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292692994 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755822082 a551903305730 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305730 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755822082 a558345756674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756674 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822082 a584115560450 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115560450) (by decide +kernel) (transport p5_40123 p4_1302 a8396810 a584115560450 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549755822082 a687194775554 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194775554 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755822082 a549755822082 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8589942792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false)}

def a8589942920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((4,0),false)}

def a8589943304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((4,0),false)}

def a8589944840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((4,0),false)}

def a8590073864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,0),false)}

def a8590467080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((4,0),false)}

def a8623497224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false)}

def a8724160520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((4,0),false)}

def a42949681160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,1),false)}

def a146028896264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,2),false)}

theorem r359 : RobS (insert first (PHP 5 4)) 2 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589942792 a8589942794 (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) r105))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589942792 a8589942794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589942824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942824 a8623628969 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a8589942792 a8589942920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942920 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589942792 a8589943304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589943304 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8589944840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589944840 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589975560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975560 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8590073864 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073864 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a8589942792 a8590467080 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590467080 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8592039944 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039944 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589942792 a8598331400 ((2,3),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a8589942792 a8623497224 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a8589942792 a8724160520 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724160520 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a9126813704 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813704 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589942792 a10737426440 ((3,3),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a42949681160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949681160) (by decide +kernel) (transport p5_40123 p4_1023 a2097674 a42949681160 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589942792 a146028896264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028896264 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589942792 a558345756680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756680 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false)}

def a2696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false)}

def a10376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,2),false)}

def a133256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false)}

def a2099336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,2),false)}

def a33556616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,0),false)}

def a536873096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,2),false)}

def a8589936776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,0),false)}

def a34359740552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,1),false)}

def a137438955656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,2),false)}

theorem r360 : RobS (insert first (PHP 5 4)) 2 (↑a2184 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2184 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2184 a137977931930 (by decide +kernel) r141)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2184 a137977931930 ((0,0),false) (by decide +kernel) (by decide +kernel) r141)
  · exact Or.inl (branch_weaken a2184 a2184 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a8623622825 ((0,2),false) (by decide +kernel) (by decide +kernel) r145)
  · exact Or.inl (branch_weaken a2184 a2184 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a2696 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2696 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2184 a2184 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a10376 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10376 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2184 a34952 ((1,3),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a2184 a133256 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133256 a8623622825 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2184 a526472 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526472 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a2099336 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099336 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2184 a8390792 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390792 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2184 a33556616 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556616 a8623622825 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2184 a134219912 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219912 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a536873096 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873096 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2184 a2147485832 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485832 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2184 a8589936776 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936776 a8623622825 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2184 a34359740552 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740552) (by decide +kernel) (transport p5_01423 p4_1302 a131594 a34359740552 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2184 a137438955656 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955656 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2184 a549755816072 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816072 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))

def a2088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false)}

def a2600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false)}

def a34856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,3),false)}

def a133160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false)}

def a8390696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,3),false)}

def a33556520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,0),false)}

def a2147485736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,3),false)}

def a8589936680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,0),false)}

def a34359740456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,1),false)}

def a549755815976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,3),false)}

theorem r361 : RobS (insert first (PHP 5 4)) 2 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2088 a551911721066 (by decide +kernel) r138)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2088 a551911721066 ((0,0),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a8623622825 ((0,3),false) (by decide +kernel) (by decide +kernel) r145)
  · exact Or.inl (branch_weaken a2088 a2600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2600 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2088 a2088 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a10280 ((1,2),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a2088 a34856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34856 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2088 a133160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133160 a8623622825 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2088 a526376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2099240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099240 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2088 a8390696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390696 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2088 a33556520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556520 a8623622825 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2088 a134219816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a536873000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873000 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2088 a2147485736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485736 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2088 a8589936680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936680 a8623622825 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2088 a34359740456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740456) (by decide +kernel) (transport p5_01423 p4_1203 a131594 a34359740456 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2088 a137438955560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955560 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2088 a549755815976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815976 a551911721066 (by decide +kernel) r138))

def a2058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false)}

def a10250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false)}

def a34826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,3),false)}

def a2099210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false)}

def a8390666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false)}

def a536872970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false)}

def a2147485706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,3),false)}

def a8623622410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((2,0),false),((3,0),false),((4,0),false)}

def a34359740426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,1),false)}

def a137438955530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,2),false)}

def a549755815946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,3),false)}

theorem r362 : RobS (insert first (PHP 5 4)) 2 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2058 a551911721066 (by decide +kernel) r138)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2058 a2058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a2058 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a551911721066 ((0,2),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a2058 a137977931930 ((0,3),false) (by decide +kernel) (by decide +kernel) r141)
  · exact Or.inr (branch_weaken a2058 a8623622410 ((1,0),true) (by decide +kernel) (by decide +kernel) (cube_mono a8623622410 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a2058 a2058 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a10250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10250 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2058 a34826 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34826 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2058 a133130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a526346 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a2099210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2058 a8390666 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2058 a33556490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a134219786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a536872970 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2058 a2147485706 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a2058 a8589936650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a2058 a34359740426 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740426) (by decide +kernel) (transport p5_01423 p4_1023 a131594 a34359740426 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2058 a137438955530 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a2058 a549755815946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r138))

def a642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false)}

def a2690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false)}

def a8834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false)}

def a524930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,1),false)}

def a2097794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,2),false)}

def a134218370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,1),false)}

def a536871554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,2),false)}

def a34359739010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,1),false)}

def a34494483110 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a137438954114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,2),false)}

theorem r363 : RobS (insert first (PHP 5 4)) 2 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a642 a137977930394 (by decide +kernel) r142)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a642 a642 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a137977930394 ((0,1),false) (by decide +kernel) (by decide +kernel) r142)
  · exact Or.inl (branch_weaken a642 a34494483110 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a642 a642 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a642 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a2690 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2690 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a642 a8834 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8834 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a642 a33410 ((1,3),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a642 a131714 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131714 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a642 a524930 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524930 a34494483110 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a2097794 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097794 a137977930394 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a642 a8389250 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389250 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a642 a33555074 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a642 a134218370 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218370 a34494483110 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a536871554 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871554 a137977930394 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a642 a2147484290 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484290 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a642 a8589935234 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a642 a34359739010 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359739010) (by decide +kernel) (transport p5_01423 p4_0312 a2097674 a34359739010 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a642 a137438954114 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954114 a137977930394 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a642 a549755814530 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))

def a546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false)}

def a2594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false)}

def a33314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,3),false)}

def a524834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,1),false)}

def a8389154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,3),false)}

def a134218274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,1),false)}

def a2147484194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,3),false)}

def a34359738914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,1),false)}

def a549755814434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,3),false)}

theorem r364 : RobS (insert first (PHP 5 4)) 2 (↑a546 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a546 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a546 a551911719530 (by decide +kernel) r139)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a546 a546 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a546 a551911719530 ((0,1),false) (by decide +kernel) (by decide +kernel) r139)
  · exact Or.inl (branch_weaken a546 a546 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a546 a34494483110 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a546 a546 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a546 a2594 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2594 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a546 a8738 ((1,2),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a546 a33314 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33314 a551911719530 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a546 a131618 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131618 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a546 a524834 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524834 a34494483110 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a546 a2097698 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097698 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a546 a8389154 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389154 a551911719530 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a546 a33554978 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554978 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a546 a134218274 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218274 a34494483110 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a546 a536871458 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871458 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a546 a2147484194 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484194 a551911719530 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a546 a8589935138 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935138 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a546 a34359738914 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359738914) (by decide +kernel) (transport p5_01423 p4_0213 a2097674 a34359738914 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a546 a137438954018 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954018 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a546 a549755814434 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814434 a551911719530 (by decide +kernel) r139))

def a522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false)}

def a33290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false)}

def a8389130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,3),false)}

def a536871434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,2),false)}

def a2147484170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,3),false)}

def a34359738890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,1),false)}

def a34494481930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((2,1),false),((3,1),false),((4,1),false)}

def a137438953994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,2),false)}

def a549755814410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,3),false)}

theorem r365 : RobS (insert first (PHP 5 4)) 2 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a522 a551911719530 (by decide +kernel) r139)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a522 a522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a522 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) r139)
  · exact Or.inl (branch_weaken a522 a137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) r142)
  · exact Or.inl (branch_weaken a522 a522 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a522 a34494481930 ((1,1),true) (by decide +kernel) (by decide +kernel) (cube_mono a34494481930 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a8714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8714 a137977930394 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a522 a33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33290 a551911719530 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a522 a131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a522 a524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097674 a137977930394 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a522 a8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389130 a551911719530 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a522 a33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a522 a134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871434 a137977930394 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a522 a2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484170 a551911719530 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a522 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a522 a34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359738890) (by decide +kernel) (transport p5_01423 p4_0123 a524810 a34359738890 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a522 a137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953994 a137977930394 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a522 a549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814410 a551911719530 (by decide +kernel) r139))

def a549755815938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,3),false)}

def a549755815970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,3),false)}

def a549755816450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,3),false)}

def a549755848706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,3),false)}

def a549755947010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,3),false)}

def a549764204546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,3),false)}

def a549789370370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,3),false)}

def a551903299586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,3),false)}

def a584115554306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,3),false)}

def a687194769410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false),((4,3),false)}

theorem r366 : RobS (insert first (PHP 5 4)) 2 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755815938 a549755815946 (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r138))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755815946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a549755815938 a549755815970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815970 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a549755815938 a549755816066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755815938 a549755816450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816450 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755824130 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824130 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755815938 a549755848706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755848706 a551911721066 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a549755815938 a549755947010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947010 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a549755815938 a549756340226 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549757913090 ((2,2),false) (by decide +kernel) (by decide +kernel) r135)
  · exact Or.inl (branch_weaken a549755815938 a549764204546 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755815938 a549789370370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789370370 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a549755815938 a549890033666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a550292686850 ((3,2),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a549755815938 a551903299586 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903299586 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755815938 a558345750530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a549755815938 a584115554306 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115554306) (by decide +kernel) (transport p5_41023 p4_1302 a2097674 a584115554306 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755815938 a687194769410 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769410 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438955522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false)}

def a137438955650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,2),false)}

def a137438956034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,2),false)}

def a137438963714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,2),false)}

def a137439086594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,2),false)}

def a137441052674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false)}

def a137472509954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,2),false)}

def a137975826434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false)}

def a171798693890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,2),false)}

theorem r367 : RobS (insert first (PHP 5 4)) 2 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438955522 a137438955530 (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) r141))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a137438955530 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a137438955522 a137438955554 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955554 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438955522 a137438955650 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955650 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a137438955522 a137438956034 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438956034 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a137438963714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438963714 a137977931930 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a137438955522 a137438988290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438988290 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438955522 a137439086594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439086594 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a137438955522 a137439479810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479810 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137441052674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438955522 a137447344130 ((2,3),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a137438955522 a137472509954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472509954 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a137438955522 a137573173250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173250 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a137975826434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975826434 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438955522 a139586439170 ((3,3),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a137438955522 a146028890114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890114 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a137438955522 a171798693890 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798693890) (by decide +kernel) (transport p5_41023 p4_1203 a2097674 a171798693890 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a687194769410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769410 a713099315210 (by decide +kernel) r112))

#print axioms r367

end RUPResearch.KernelDominance7
