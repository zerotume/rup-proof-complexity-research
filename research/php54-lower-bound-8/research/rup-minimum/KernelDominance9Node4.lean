import KernelDominance9Node3

namespace RUPResearch.KernelDominance9

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137438953480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false)}

def a137438953608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,2),false)}

def a137438953992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,2),false)}

def a137438955528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,2),false)}

def a137438961672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false)}

def a137438986248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,2),false)}

def a137447342088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,2),false)}

def a137472507912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,2),false)}

def a137573171208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,2),false)}

def a137975824392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,2),false)}

def a139586437128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,2),false)}

def a146028888072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,2),false)}

def a171798691848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false),((4,2),false)}

def a687194767368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false),((4,3),false)}

theorem r64 : RobS (insert first (PHP 5 4)) 3 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953480 a137438953482 (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953480 a137438953482 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137438953480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953480 a137438953512 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217768 a137438953512 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a137438953480 a137438953608 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01342 p4_0312 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137438953992 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438955522 a137438953992 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a137438953480 a137438955528 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a137438953480 a137438961672 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137438986248 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a2147491848 a137438986248 (by decide +kernel) (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a137438953480 a137439084552 ((2,0),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a137438953480 a137439477768 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a137438953480 a137441050632 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953480 a137447342088 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a137447342088) (by decide +kernel) (transport p5_04213 p4_1230 a2099202 a137447342088 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a137438953480 a137472507912 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a549755944968 a137472507912 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a137438953480 a137573171208 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a137438953480 a137975824392 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137975824392) (by decide +kernel) (transport p5_34012 p4_2103 a524802 a137975824392 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a137438953480 a139586437128 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a549757911048 a139586437128 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a137438953480 a146028888072 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a137438953480 a171798691848 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171798691848) (by decide +kernel) (transport p5_40123 p4_1203 a522 a171798691848 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137438953480 a137438953480 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953480 a687194767368 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))

def a524290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false)}

def a524322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false)}

def a524418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false)}

def a526338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false)}

def a532482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false)}

def a557058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false)}

def a8912898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false)}

def a34078722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false)}

def a537395202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false)}

def a8590458882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false)}

def a34360262658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false)}

def a137439477762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,2),false)}

theorem r65 : RobS (insert first (PHP 5 4)) 3 (↑a524290 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524290 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524290 a524298 (by decide +kernel) r31)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524290 a524290 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524290 a524298 ((0,1),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a524290 a524322 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a524418 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01432 p4_0321 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a524802 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a526338 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a532482 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2099202 a532482 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a524290 a557058 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a137438955522 a557058 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a524290 a655362 ((2,0),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a524290 a524290 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524290 a2621442 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a8912898 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8912898) (by decide +kernel) (transport p5_20134 p4_1302 a8202 a8912898 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a524290 a34078722 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a134742018 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a537395202 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537395202) (by decide +kernel) (transport p5_02314 p4_0123 a2099202 a537395202 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a524290 a2148007938 ((3,3),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a524290 a8590458882 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20143 p4_2130 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a34360262658 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262658) (by decide +kernel) (transport p5_24013 p4_1023 a524802 a34360262658 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a524290 a137439477762 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01423 p4_0231 first a2148007938 a137439477762 (by decide +kernel) (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a524290 a549756338178 ((4,3),false) (by decide +kernel) (by decide +kernel) r40)

def a131074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false)}

def a131106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false)}

def a131202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false)}

def a133122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false)}

def a139266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false)}

def a163842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false)}

def a2228226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false)}

def a8519682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false)}

def a537001986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,2),false)}

def a8590065666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false)}

def a34359869442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,1),false)}

def a137439084546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,2),false)}

def a549755944962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,3),false)}

theorem r66 : RobS (insert first (PHP 5 4)) 3 (↑a131074 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131074 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131074 a131082 (by decide +kernel) r33)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131074 a131074 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131074 a131082 ((0,1),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a131074 a131106 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a131082 a131106 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a131074 a131202 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8589934602 a131202 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a131074 a131586 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a133122 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a131074 a139266 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139266 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a131074 a163842 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163842 a8623663362 (by decide +kernel) (learned_transport p5_10342 p4_0312 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a131074 a131074 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131074 a655362 ((2,1),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a131074 a2228226 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a655362 a2228226 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a131074 a8519682 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8519682) (by decide +kernel) (transport p5_20134 p4_0312 a522 a8519682 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a131074 a33685506 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a131074 a134348802 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a537001986 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537001986) (by decide +kernel) (transport p5_02314 p4_0213 a524802 a537001986 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a131074 a2147614722 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a8590065666 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a131074 a34359869442 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869442) (by decide +kernel) (transport p5_02413 p4_0123 a524802 a34359869442 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a131074 a137439084546 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2310 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a549755944962 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2310 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8589934600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false)}

def a8589934728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false)}

def a8589935112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,0),false)}

def a8589936648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,0),false)}

def a8589942792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false)}

def a8589967368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false)}

def a8598323208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false)}

def a8623489032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false)}

def a8724152328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,0),false)}

def a9126805512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false)}

def a10737418248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false)}

def a42949672968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,1),false)}

def a558345748488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,3),false)}

theorem r67 : RobS (insert first (PHP 5 4)) 3 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934600 a8589934602 (by decide +kernel) r34)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934600 a8589934602 ((0,0),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a8589934632 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8589934600 a8589934728 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8589934600 a8589935112 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935112 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8589934600 a8589936648 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a8589934600 a8589942792 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a33562632 a8589942792 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589934600 a8589967368 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a33562632 a8589967368 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589934600 a8590065672 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8589934600 a8590458888 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a8589934600 a8592031752 ((2,2),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a8589934600 a8598323208 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8598323208) (by decide +kernel) (transport p5_40213 p4_0132 a2099202 a8598323208 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8589934600 a8623489032 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8589934600 a8724152328 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a8589934600 a9126805512 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a9126805512) (by decide +kernel) (transport p5_40312 p4_0123 a2099202 a9126805512 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8589934600 a10737418248 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8592031752 a10737418248 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a42949672968 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672968) (by decide +kernel) (transport p5_40123 p4_1023 a522 a42949672968 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8589934600 a146028888072 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a8589934600 a558345748488 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))

def a2056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false)}

def a2184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false)}

def a2568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false)}

def a10248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false)}

def a34824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false)}

def a8390664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false)}

def a33556488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false)}

def a134219784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false)}

def a536872968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false)}

def a2147485704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false)}

def a34359740424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,1),false)}

def a549755815944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,3),false)}

theorem r68 : RobS (insert first (PHP 5 4)) 3 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2056 a2058 (by decide +kernel) r43)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2056 a2058 ((0,0),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a2056 a2056 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a2088 ((0,2),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a2056 a2184 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2088 a2184 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2056 a2568 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2058 a2568 (by decide +kernel) (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a2056 a2056 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a10248 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2056 a34824 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10324 p4_0132 first a2088 a34824 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a2056 a133128 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a526344 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a2056 a2099208 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a8390664 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8390664) (by decide +kernel) (transport p5_01234 p4_1302 a524802 a8390664 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2056 a33556488 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30142 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a134219784 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a713099315208 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a2056 a536872968 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536872968) (by decide +kernel) (transport p5_01324 p4_1203 a524802 a536872968 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2056 a2147485704 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485704 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30142 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a8589936648 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a2056 a34359740424 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359740424) (by decide +kernel) (transport p5_01423 p4_1023 a131586 a34359740424 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a2056 a137438955528 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a2056 a549755815944 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a551910277248 a713099315208 (by decide +kernel) (by decide +kernel) r49)))

def a8200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false)}

def a8328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false)}

def a8712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false)}

def a40968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false)}

def a8396808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false)}

def a134225928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false)}

def a536879112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false)}

def a34359746568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false)}

def a549755822088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,3),false)}

theorem r69 : RobS (insert first (PHP 5 4)) 3 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8200 a8202 (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8200 a8202 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a8200 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a8232 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a8200 a8328 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a8712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8712 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a10248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a8200 a8200 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a40968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40968 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a139272 ((2,0),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a8200 a532488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a2105352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a8396808 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8396808) (by decide +kernel) (transport p5_01234 p4_1230 a2099202 a8396808 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8200 a33562632 ((3,0),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a8200 a134225928 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10423 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a536879112 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536879112) (by decide +kernel) (transport p5_13024 p4_2103 a524802 a536879112 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8200 a2147491848 ((3,3),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a8200 a8589942792 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a33562632 a8589942792 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8200 a34359746568 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359746568) (by decide +kernel) (transport p5_04123 p4_1203 a524802 a34359746568 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8200 a137438961672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01324 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a549755822088 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2147491848 a549755822088 (by decide +kernel) (by decide +kernel) r44))

def a2050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false)}

def a2082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false)}

def a2178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false)}

def a2562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false)}

def a10242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false)}

def a34818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false)}

def a8390658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false)}

def a33556482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false)}

def a134219778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false)}

def a536872962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false)}

def a2147485698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false)}

def a8589936642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false)}

def a34359740418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false)}

def a549755815938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,3),false)}

theorem r70 : RobS (insert first (PHP 5 4)) 3 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2050 a2058 (by decide +kernel) r43)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2050 a2050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a2058 ((0,1),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a2050 a2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2082 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01432 p4_0321 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2050 a2050 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a10242 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10242 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a2050 a34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10324 p4_0132 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a2050 a133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a2050 a526338 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01423 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a2050 a8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8390658) (by decide +kernel) (transport p5_01234 p4_0132 a2099202 a8390658 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2050 a33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10324 p4_0132 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a2050 a134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01432 p4_0321 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536872962) (by decide +kernel) (transport p5_01324 p4_0123 a2099202 a536872962 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2050 a2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2099202 a2147485698 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a2050 a8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r50)))
  · exact Or.inl (branch_weaken a2050 a34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359740418) (by decide +kernel) (transport p5_14023 p4_1023 a524802 a34359740418 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2050 a137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a2050 a549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a137438955522 a549755815938 (by decide +kernel) (by decide +kernel) r48))

def a514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false)}

def a546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false)}

def a642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false)}

def a8706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false)}

def a33282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false)}

def a2097666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false)}

def a8389122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false)}

def a33554946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false)}

def a134218242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false)}

def a536871426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false)}

def a2147484162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false)}

def a8589935106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false)}

def a34359738882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,1),false)}

def a137438953986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,2),false)}

def a549755814402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,3),false)}

theorem r71 : RobS (insert first (PHP 5 4)) 3 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a514 a522 (by decide +kernel) r47)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a514 a514 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a522 ((0,1),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a514 a546 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a522 a546 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a514 a642 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a522 a642 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a514 a514 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a2562 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a514 a8706 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a522 a8706 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a514 a33282 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a522 a33282 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a514 a131586 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a524802 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a2097666 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097666 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20143 p4_2130 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a8389122 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8389122) (by decide +kernel) (transport p5_01234 p4_0312 a524802 a8389122 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a514 a33554946 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20134 p4_1230 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a134218242 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1320 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a536871426 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536871426) (by decide +kernel) (transport p5_01324 p4_0213 a524802 a536871426 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a514 a2147484162 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484162 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30142 p4_3120 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a8589935106 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 2 (↑a8634565122) (by decide +kernel) (transport p5_20143 p4_2130 a551911719018 a8634565122 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a34359738882 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738882) (by decide +kernel) (transport p5_01423 p4_0123 a524802 a34359738882 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a514 a137438953986 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953986 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2310 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a549755814402 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40132 p4_3210 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a524288 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false)}

def a524320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false)}

def a524416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false)}

def a524800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false)}

def a526336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false)}

def a532480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false)}

def a557056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false)}

def a8912896 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false)}

def a34078720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false)}

def a537395200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false)}

def a8590458880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false)}

def a34360262656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false)}

def a137439477760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,2),false)}

theorem r72 : RobS (insert first (PHP 5 4)) 4 (↑a524288 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a524288 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524288 a524290 (by decide +kernel) r65)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524288 a524290 ((0,0),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a524288 a524296 ((0,1),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a524288 a524320 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2097160 a524320 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a524288 a524416 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a137438953480 a524416 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a524288 a524800 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524290 a524800 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a524288 a526336 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524296 a526336 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a524288 a532480 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2097160 a532480 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a524288 a557056 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a137438953480 a557056 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a524288 a655360 ((2,0),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a524288 a524288 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524288 a2621440 ((2,2),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a524288 a8912896 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 3 (↑a8912896) (by decide +kernel) (transport p5_20134 p4_1302 a10 a8912896 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a524288 a34078720 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a134348800 a34078720 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a524288 a134742016 ((3,1),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a524288 a537395200 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a537395200) (by decide +kernel) (transport p5_23014 p4_1203 a2050 a537395200 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a524288 a2148007936 ((3,3),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a524288 a8590458880 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01423 p4_0231 first a2147614720 a8590458880 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a524288 a34360262656 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34360262656) (by decide +kernel) (transport p5_24013 p4_1023 a514 a34360262656 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a524288 a137439477760 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01423 p4_0231 first a2148007936 a137439477760 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a524288 a549756338176 ((4,3),false) (by decide +kernel) (by decide +kernel) r56)

def a131072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false)}

def a131104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false)}

def a131200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false)}

def a131584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false)}

def a133120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false)}

def a139264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false)}

def a163840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false)}

def a2228224 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false)}

def a8519680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false)}

def a537001984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false)}

def a8590065664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false)}

def a34359869440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,1),false)}

def a137439084544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,2),false)}

def a549755944960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,3),false)}

theorem r73 : RobS (insert first (PHP 5 4)) 4 (↑a131072 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a131072 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131072 a131074 (by decide +kernel) r66)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131072 a131074 ((0,0),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a131072 a131080 ((0,1),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a131072 a131104 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a131080 a131104 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a131072 a131200 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8589934600 a131200 (by decide +kernel) (by decide +kernel) r67))
  · exact Or.inl (branch_weaken a131072 a131584 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131074 a131584 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a131072 a133120 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131080 a133120 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a131072 a139264 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a131080 a139264 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a131072 a163840 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a8589934600 a163840 (by decide +kernel) (by decide +kernel) r67))
  · exact Or.inl (branch_weaken a131072 a131072 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131072 a655360 ((2,1),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a131072 a2228224 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a655360 a2228224 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a131072 a8519680 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 3 (↑a8519680) (by decide +kernel) (transport p5_20134 p4_0312 a10 a8519680 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a131072 a33685504 ((3,0),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a131072 a134348800 ((3,1),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a131072 a537001984 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a537001984) (by decide +kernel) (transport p5_23014 p4_0213 a2050 a537001984 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a131072 a2147614720 ((3,3),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a131072 a8590065664 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a33685504 a8590065664 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a131072 a34359869440 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359869440) (by decide +kernel) (transport p5_24013 p4_0123 a2050 a34359869440 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a131072 a137439084544 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134348800 a137439084544 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a131072 a549755944960 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2147614720 a549755944960 (by decide +kernel) (by decide +kernel) r58))

def a8 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false)}

def a136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false)}

def a520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false)}

def a32776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false)}

def a8388616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false)}

def a33554440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false)}

def a134217736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false)}

def a536870920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false)}

def a2147483656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false)}

def a34359738376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false)}

def a549755813896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,3),false)}

theorem r74 : RobS (insert first (PHP 5 4)) 4 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8 a10 (by decide +kernel) r63)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8 a10 ((0,0),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a8 a8 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8 a40 ((0,2),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a8 a136 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a40 a136 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a8 a520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2050 a520 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a8 a2056 ((1,1),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a8 a8200 ((1,2),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a8 a32776 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8200 a32776 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a8 a131080 ((2,0),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a8 a524296 ((2,1),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a8 a2097160 ((2,2),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a8 a8388616 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 3 (↑a8388616) (by decide +kernel) (transport p5_02134 p4_1302 a2050 a8388616 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a8 a33554440 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a131080 a33554440 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a8 a134217736 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a524296 a134217736 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a8 a536870920 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a536870920) (by decide +kernel) (transport p5_03124 p4_1203 a2050 a536870920 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a8 a2147483656 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2097160 a2147483656 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a8 a8589934600 ((4,0),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a8 a34359738376 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738376) (by decide +kernel) (transport p5_04123 p4_1023 a514 a34359738376 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a8 a137438953480 ((4,2),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a8 a549755813896 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a137438953480 a549755813896 (by decide +kernel) (by decide +kernel) r64))

def a2 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false)}

def a34 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false)}

def a130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false)}

def a8194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false)}

def a32770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false)}

def a2097154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false)}

def a8388610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false)}

def a33554434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false)}

def a134217730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false)}

def a536870914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false)}

def a2147483650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false)}

def a8589934594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false)}

def a34359738370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false)}

def a137438953474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false)}

def a549755813890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,3),false)}

theorem r75 : RobS (insert first (PHP 5 4)) 4 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2 a10 (by decide +kernel) r63)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2 a2 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a2 a34 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10 a34 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a2 a130 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a10 a130 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a2 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a2 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a2 a8194 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2050 a8194 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a2 a32770 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a2050 a32770 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a2 a131074 ((2,0),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a2 a524290 ((2,1),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a2 a2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524290 a2097154 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a2 a8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 3 (↑a8388610) (by decide +kernel) (transport p5_02134 p4_0312 a2050 a8388610 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a131074 a33554434 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a2 a134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a524290 a134217730 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a2 a536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a536870914) (by decide +kernel) (transport p5_03124 p4_0213 a2050 a536870914 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a524290 a2147483650 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a2 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01423 p4_0231 first a131074 a8589934594 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a2 a34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738370) (by decide +kernel) (transport p5_04123 p4_0123 a2050 a34359738370 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01423 p4_0231 first a524290 a137438953474 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a2 a549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01432 p4_0321 first a524290 a549755813890 (by decide +kernel) (by decide +kernel) r65))

def a0 : Finset (Literal (Fin 5 × Fin 4)) := ∅

def a32 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false)}

def a128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false)}

def a512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false)}

def a2048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false)}

def a8192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false)}

def a32768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false)}

def a2097152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false)}

def a8388608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false)}

def a33554432 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false)}

def a134217728 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false)}

def a536870912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false)}

def a2147483648 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false)}

def a8589934592 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false)}

def a34359738368 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false)}

def a137438953472 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false)}

def a549755813888 : Finset (Literal (Fin 5 × Fin 4)) := {((4,3),false)}

theorem r76 : RobS (insert first (PHP 5 4)) 5 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 4 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a0 a2 (by decide +kernel) r75)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a0 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) r75)
  · exact Or.inl (branch_weaken a0 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a0 a32 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8 a32 (by decide +kernel) (by decide +kernel) r74))
  · exact Or.inl (branch_weaken a0 a128 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8 a128 (by decide +kernel) (by decide +kernel) r74))
  · exact Or.inl (branch_weaken a0 a512 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2 a512 (by decide +kernel) (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a0 a2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8 a2048 (by decide +kernel) (by decide +kernel) r74))
  · exact Or.inl (branch_weaken a0 a8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8 a8192 (by decide +kernel) (by decide +kernel) r74))
  · exact Or.inl (branch_weaken a0 a32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a8 a32768 (by decide +kernel) (by decide +kernel) r74))
  · exact Or.inl (branch_weaken a0 a131072 ((2,0),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a0 a524288 ((2,1),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a0 a2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524288 a2097152 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a0 a8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 4 (↑a8388608) (by decide +kernel) (transport p5_20134 p4_3012 a2 a8388608 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a131072 a33554432 (by decide +kernel) (by decide +kernel) r73))
  · exact Or.inl (branch_weaken a0 a134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a524288 a134217728 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a0 a536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 4 (↑a536870912) (by decide +kernel) (transport p5_30124 p4_2013 a2 a536870912 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a524288 a2147483648 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a0 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01423 p4_0231 first a131072 a8589934592 (by decide +kernel) (by decide +kernel) r73))
  · exact Or.inl (branch_weaken a0 a34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 4 (↑a34359738368) (by decide +kernel) (transport p5_40123 p4_1023 a2 a34359738368 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01423 p4_0231 first a524288 a137438953472 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a0 a549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01432 p4_0321 first a524288 a549755813888 (by decide +kernel) (by decide +kernel) r72))

#print axioms r76

end RUPResearch.KernelDominance9
