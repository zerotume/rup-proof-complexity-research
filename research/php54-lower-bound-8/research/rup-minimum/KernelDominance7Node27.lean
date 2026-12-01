import KernelDominance7Node26

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a33685504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false)}

def a33685506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false)}

def a33685512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false)}

def a33685536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false)}

def a33685632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false)}

def a33686016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false)}

def a33687552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false)}

def a33693696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false)}

def a33718272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false)}

def a34393423872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,1),false)}

theorem r432 : RobS (insert first (PHP 5 4)) 3 (↑a33685504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33685504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33685504 a33685506 (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33685504 a33685506 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33685504 a33685512 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33685504 a33685536 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685536 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33685504 a33685632 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33685504 a33686016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33686016 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33685504 a33687552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33687552 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33685504 a33693696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693696 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33685504 a33718272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718272 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33685504 a33685504 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33685504 a34209792 ((2,1),false) (by decide +kernel) (by decide +kernel) r177)
  · exact Or.inl (branch_weaken a33685504 a35782656 ((2,2),false) (by decide +kernel) (by decide +kernel) r183)
  · exact Or.inl (branch_weaken a33685504 a42074112 ((2,3),false) (by decide +kernel) (by decide +kernel) r182)
  · exact Or.inl (branch_weaken a33685504 a33685504 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33685504 a167903232 ((3,1),false) (by decide +kernel) (by decide +kernel) r172)
  · exact Or.inl (branch_weaken a33685504 a570556416 ((3,2),false) (by decide +kernel) (by decide +kernel) r175)
  · exact Or.inl (branch_weaken a33685504 a2181169152 ((3,3),false) (by decide +kernel) (by decide +kernel) r173)
  · exact Or.inl (branch_weaken a33685504 a8623620096 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33685504 a34393423872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393423872) (by decide +kernel) (transport p5_23401 p4_0123 a524802 a34393423872 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33685504 a137472638976 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638976 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33685504 a549789499392 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2147614720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false)}

def a2147614722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,3),false)}

def a2147614848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,3),false)}

def a2147615232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,3),false)}

def a2147616768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,3),false)}

def a2147622912 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,3),false)}

def a2147647488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,3),false)}

def a36507353088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,1),false)}

theorem r433 : RobS (insert first (PHP 5 4)) 3 (↑a2147614720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147614720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614720 a2147614722 (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) r387))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614720 a2147614722 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147614720 a2147614728 ((0,1),false) (by decide +kernel) (by decide +kernel) r281)
  · exact Or.inl (branch_weaken a2147614720 a2147614752 ((0,2),false) (by decide +kernel) (by decide +kernel) r309)
  · exact Or.inl (branch_weaken a2147614720 a2147614848 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147615232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615232 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147614720 a2147616768 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147614728 a2147616768 (by decide +kernel) (by decide +kernel) r281))
  · exact Or.inl (branch_weaken a2147614720 a2147622912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147614752 a2147622912 (by decide +kernel) (by decide +kernel) r309))
  · exact Or.inl (branch_weaken a2147614720 a2147647488 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147614720 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614720 a2148139008 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2149711872 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711872 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2156003328 ((2,3),false) (by decide +kernel) (by decide +kernel) r180)
  · exact Or.inl (branch_weaken a2147614720 a2181169152 ((3,0),false) (by decide +kernel) (by decide +kernel) r173)
  · exact Or.inl (branch_weaken a2147614720 a2281832448 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147614720 a2684485632 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485632 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147614720 a2147614720 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614720 a10737549312 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549312 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147614720 a36507353088 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507353088) (by decide +kernel) (transport p5_24301 p4_0132 a2099202 a36507353088 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2147614720 a139586568192 ((4,2),false) (by decide +kernel) (by decide +kernel) r208)
  · exact Or.inl (branch_weaken a2147614720 a551903428608 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a35651584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false)}

def a35651586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false)}

def a35651616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,0),false)}

def a35652096 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,0),false)}

def a35653632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,0),false)}

def a35659776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,0),false)}

def a35684352 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,0),false)}

def a34395389952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,1),false)}

theorem r434 : RobS (insert first (PHP 5 4)) 3 (↑a35651584 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a35651584 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35651584 a35651586 (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35651584 a35651586 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a35651584 a35651592 ((0,1),false) (by decide +kernel) (by decide +kernel) r282)
  · exact Or.inl (branch_weaken a35651584 a35651616 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651616 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a35651712 ((0,3),false) (by decide +kernel) (by decide +kernel) r304)
  · exact Or.inl (branch_weaken a35651584 a35652096 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35652096 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a35651584 a35653632 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35651592 a35653632 (by decide +kernel) (by decide +kernel) r282))
  · exact Or.inl (branch_weaken a35651584 a35659776 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659776 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a35684352 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35651712 a35684352 (by decide +kernel) (by decide +kernel) r304))
  · exact Or.inl (branch_weaken a35651584 a35782656 ((2,0),false) (by decide +kernel) (by decide +kernel) r183)
  · exact Or.inl (branch_weaken a35651584 a36175872 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a35651584 a35651584 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651584 a44040192 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040192 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a35651584 a35651584 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651584 a169869312 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a572522496 ((3,2),false) (by decide +kernel) (by decide +kernel) r174)
  · exact Or.inl (branch_weaken a35651584 a2183135232 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a8625586176 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586176 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a35651584 a34395389952 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34395389952) (by decide +kernel) (transport p5_34201 p4_0123 a2099202 a34395389952 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a35651584 a137474605056 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605056 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a549791465472 ((4,3),false) (by decide +kernel) (by decide +kernel) r212)

def a537001984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false)}

def a537001986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,2),false)}

def a537002016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,2),false)}

def a537002496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,2),false)}

def a537004032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,2),false)}

def a537010176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,2),false)}

def a537034752 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,2),false)}

def a34896740352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,1),false)}

theorem r435 : RobS (insert first (PHP 5 4)) 3 (↑a537001984 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a537001984 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537001984 a537001986 (by decide +kernel) (cube_mono a537001986 a11425415682 (by decide +kernel) r387))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537001984 a537001986 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001986 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a537001984 a537001992 ((0,1),false) (by decide +kernel) (by decide +kernel) r283)
  · exact Or.inl (branch_weaken a537001984 a537002016 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002016 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537001984 a537002112 ((0,3),false) (by decide +kernel) (by decide +kernel) r305)
  · exact Or.inl (branch_weaken a537001984 a537002496 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002496 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a537001984 a537004032 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537001992 a537004032 (by decide +kernel) (by decide +kernel) r283))
  · exact Or.inl (branch_weaken a537001984 a537010176 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537010176 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537001984 a537034752 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537002112 a537034752 (by decide +kernel) (by decide +kernel) r305))
  · exact Or.inl (branch_weaken a537001984 a537001984 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001984 a537526272 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526272 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537001984 a539099136 ((2,2),false) (by decide +kernel) (by decide +kernel) r181)
  · exact Or.inl (branch_weaken a537001984 a545390592 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390592 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537001984 a570556416 ((3,0),false) (by decide +kernel) (by decide +kernel) r175)
  · exact Or.inl (branch_weaken a537001984 a671219712 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219712 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a537001984 a537001984 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001984 a2684485632 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485632 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a537001984 a9126936576 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936576 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a537001984 a34896740352 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34896740352) (by decide +kernel) (transport p5_24301 p4_0123 a2099202 a34896740352 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a537001984 a137975955456 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955456 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a537001984 a550292815872 ((4,3),false) (by decide +kernel) (by decide +kernel) r213)

def a549764202496 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,3),false)}

def a549764202498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,3),false)}

def a549764202504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,3),false)}

def a549764202528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,3),false)}

def a549764202624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,3),false)}

def a549764203008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,3),false)}

def a549764204544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,3),false)}

def a549764210688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,3),false)}

def a549764235264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,3),false)}

def a584123940864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,1),false),((4,3),false)}

theorem r436 : RobS (insert first (PHP 5 4)) 3 (↑a549764202496 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549764202496 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549764202496 a549764202498 (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549764202496 a549764202498 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549764202496 a549764202504 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549764202496 a549764202528 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202528 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549764202496 a549764202624 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549764202496 a549764203008 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764203008 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549764202496 a549764204544 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204544 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549764202496 a549764210688 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210688 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549764202496 a549764235264 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764235264 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549764202496 a549764333568 ((2,0),false) (by decide +kernel) (by decide +kernel) r197)
  · exact Or.inl (branch_weaken a549764202496 a549764726784 ((2,1),false) (by decide +kernel) (by decide +kernel) r195)
  · exact Or.inl (branch_weaken a549764202496 a549766299648 ((2,2),false) (by decide +kernel) (by decide +kernel) r193)
  · exact Or.inl (branch_weaken a549764202496 a549764202496 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764202496 a549797756928 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549764202496 a549898420224 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420224 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549764202496 a550301073408 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073408 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549764202496 a551911686144 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911686144 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549764202496 a558354137088 ((4,0),false) (by decide +kernel) (by decide +kernel) r185)
  · exact Or.inl (branch_weaken a549764202496 a584123940864 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584123940864) (by decide +kernel) (transport p5_42013 p4_3102 a522 a584123940864 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549764202496 a687203155968 ((4,2),false) (by decide +kernel) (by decide +kernel) r184)
  · exact Or.inl (branch_weaken a549764202496 a549764202496 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137447342080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,2),false)}

def a137447342112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,2),false)}

def a137447342208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,2),false)}

def a137447342592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,2),false)}

def a137447344128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,2),false)}

def a137447350272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,2),false)}

def a137447374848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,2),false)}

def a171807080448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,1),false),((4,2),false)}

theorem r437 : RobS (insert first (PHP 5 4)) 3 (↑a137447342080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137447342080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447342080 a137447342082 (by decide +kernel) r337)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447342080 a137447342082 ((0,0),false) (by decide +kernel) (by decide +kernel) r337)
  · exact Or.inl (branch_weaken a137447342080 a137447342088 ((0,1),false) (by decide +kernel) (by decide +kernel) r332)
  · exact Or.inl (branch_weaken a137447342080 a137447342112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342112 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137447342080 a137447342208 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342208 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a137447342592 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137447342082 a137447342592 (by decide +kernel) (by decide +kernel) r337))
  · exact Or.inl (branch_weaken a137447342080 a137447344128 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137447342088 a137447344128 (by decide +kernel) (by decide +kernel) r332))
  · exact Or.inl (branch_weaken a137447342080 a137447350272 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350272 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137447342080 a137447374848 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a137447473152 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473152 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137447342080 a137447866368 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866368 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137447342080 a137449439232 ((2,2),false) (by decide +kernel) (by decide +kernel) r194)
  · exact Or.inl (branch_weaken a137447342080 a137447342080 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342080 a137480896512 ((3,0),false) (by decide +kernel) (by decide +kernel) r189)
  · exact Or.inl (branch_weaken a137447342080 a137581559808 ((3,1),false) (by decide +kernel) (by decide +kernel) r188)
  · exact Or.inl (branch_weaken a137447342080 a137984212992 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212992 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137447342080 a139594825728 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a146037276672 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276672 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a171807080448 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171807080448) (by decide +kernel) (transport p5_42013 p4_1230 a8202 a171807080448 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a137447342080 a137447342080 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342080 a687203155968 ((4,3),false) (by decide +kernel) (by decide +kernel) r184)

def a8598323200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false)}

def a8598323202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false)}

def a8598323328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,0),false)}

def a8598323712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,0),false)}

def a8598325248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,0),false)}

def a8598331392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,0),false)}

def a8598355968 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,0),false)}

def a42958061568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false),((4,1),false)}

theorem r438 : RobS (insert first (PHP 5 4)) 3 (↑a8598323200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8598323200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598323200 a8598323202 (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598323200 a8598323202 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8598323200 a8598323208 ((0,1),false) (by decide +kernel) (by decide +kernel) r335)
  · exact Or.inl (branch_weaken a8598323200 a8598323232 ((0,2),false) (by decide +kernel) (by decide +kernel) r324)
  · exact Or.inl (branch_weaken a8598323200 a8598323328 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a8598323712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323712 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8598323200 a8598325248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8598323208 a8598325248 (by decide +kernel) (by decide +kernel) r335))
  · exact Or.inl (branch_weaken a8598323200 a8598331392 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8598323232 a8598331392 (by decide +kernel) (by decide +kernel) r324))
  · exact Or.inl (branch_weaken a8598323200 a8598355968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355968 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a8598454272 ((2,0),false) (by decide +kernel) (by decide +kernel) r201)
  · exact Or.inl (branch_weaken a8598323200 a8598847488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847488 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8598323200 a8600420352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420352 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8598323200 a8598323200 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323200 a8631877632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8598323200 a8732540928 ((3,1),false) (by decide +kernel) (by decide +kernel) r190)
  · exact Or.inl (branch_weaken a8598323200 a9135194112 ((3,2),false) (by decide +kernel) (by decide +kernel) r186)
  · exact Or.inl (branch_weaken a8598323200 a10745806848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a8598323200 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323200 a42958061568 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42958061568) (by decide +kernel) (transport p5_42013 p4_0132 a8202 a42958061568 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8598323200 a146037276672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276672 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a558354137088 ((4,3),false) (by decide +kernel) (by decide +kernel) r185)

def a137441050624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,2),false)}

def a137441050626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,2),false)}

def a137441050632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,2),false)}

def a137441050656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,2),false)}

def a137441050752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,2),false)}

def a137441051136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,2),false)}

def a137441052672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,2),false)}

def a137441058816 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,2),false)}

def a137441083392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,2),false)}

def a171800788992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,1),false),((4,2),false)}

theorem r439 : RobS (insert first (PHP 5 4)) 3 (↑a137441050624 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137441050624 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137441050624 a137441050626 (by decide +kernel) (cube_mono a137441050626 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137441050624 a137441050626 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050626 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137441050624 a137441050632 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137441050624 a137441050656 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050656 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137441050624 a137441050752 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050752 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137441050624 a137441051136 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441051136 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137441050624 a137441052672 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052672 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137441050624 a137441058816 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441058816 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137441050624 a137441083392 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083392 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137441050624 a137441181696 ((2,0),false) (by decide +kernel) (by decide +kernel) r198)
  · exact Or.inl (branch_weaken a137441050624 a137441574912 ((2,1),false) (by decide +kernel) (by decide +kernel) r196)
  · exact Or.inl (branch_weaken a137441050624 a137441050624 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441050624 a137449439232 ((2,3),false) (by decide +kernel) (by decide +kernel) r194)
  · exact Or.inl (branch_weaken a137441050624 a137474605056 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605056 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137441050624 a137575268352 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137441050624 a137977921536 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137977921536 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137441050624 a139588534272 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534272 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137441050624 a146030985216 ((4,0),false) (by decide +kernel) (by decide +kernel) r192)
  · exact Or.inl (branch_weaken a137441050624 a171800788992 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171800788992) (by decide +kernel) (transport p5_42013 p4_2103 a522 a171800788992 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137441050624 a137441050624 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441050624 a687196864512 ((4,3),false) (by decide +kernel) (by decide +kernel) r191)

def a549757911040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,3),false)}

def a549757911072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,3),false)}

def a549757911168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,3),false)}

def a549757911552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,3),false)}

def a549757913088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,3),false)}

def a549757919232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,3),false)}

def a549757943808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,3),false)}

def a584117649408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,1),false),((4,3),false)}

theorem r440 : RobS (insert first (PHP 5 4)) 3 (↑a549757911040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549757911040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757911040 a549757911042 (by decide +kernel) r338)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757911040 a549757911042 ((0,0),false) (by decide +kernel) (by decide +kernel) r338)
  · exact Or.inl (branch_weaken a549757911040 a549757911048 ((0,1),false) (by decide +kernel) (by decide +kernel) r331)
  · exact Or.inl (branch_weaken a549757911040 a549757911072 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911072 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549757911168 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911168 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549757911552 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549757911042 a549757911552 (by decide +kernel) (by decide +kernel) r338))
  · exact Or.inl (branch_weaken a549757911040 a549757913088 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549757911048 a549757913088 (by decide +kernel) (by decide +kernel) r331))
  · exact Or.inl (branch_weaken a549757911040 a549757919232 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919232 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549757943808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943808 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549758042112 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042112 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549758435328 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549757911040 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911040 a549766299648 ((2,3),false) (by decide +kernel) (by decide +kernel) r193)
  · exact Or.inl (branch_weaken a549757911040 a549791465472 ((3,0),false) (by decide +kernel) (by decide +kernel) r212)
  · exact Or.inl (branch_weaken a549757911040 a549892128768 ((3,1),false) (by decide +kernel) (by decide +kernel) r210)
  · exact Or.inl (branch_weaken a549757911040 a550294781952 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781952 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a551905394688 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394688 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a558347845632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845632 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a584117649408 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584117649408) (by decide +kernel) (transport p5_42013 p4_1320 a8202 a584117649408 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549757911040 a687196864512 ((4,2),false) (by decide +kernel) (by decide +kernel) r191)
  · exact Or.inl (branch_weaken a549757911040 a549757911040 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8592031744 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false)}

def a8592031746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false)}

def a8592031776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,0),false)}

def a8592032256 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,0),false)}

def a8592033792 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,0),false)}

def a8592039936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,0),false)}

def a8592064512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,0),false)}

def a42951770112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false),((4,1),false)}

theorem r441 : RobS (insert first (PHP 5 4)) 3 (↑a8592031744 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8592031744 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592031744 a8592031746 (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592031744 a8592031746 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8592031744 a8592031752 ((0,1),false) (by decide +kernel) (by decide +kernel) r336)
  · exact Or.inl (branch_weaken a8592031744 a8592031776 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031776 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8592031744 a8592031872 ((0,3),false) (by decide +kernel) (by decide +kernel) r323)
  · exact Or.inl (branch_weaken a8592031744 a8592032256 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592032256 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8592031744 a8592033792 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8592031752 a8592033792 (by decide +kernel) (by decide +kernel) r336))
  · exact Or.inl (branch_weaken a8592031744 a8592039936 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039936 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8592031744 a8592064512 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8592031872 a8592064512 (by decide +kernel) (by decide +kernel) r323))
  · exact Or.inl (branch_weaken a8592031744 a8592162816 ((2,0),false) (by decide +kernel) (by decide +kernel) r202)
  · exact Or.inl (branch_weaken a8592031744 a8592556032 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8592031744 a8592031744 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031744 a8600420352 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420352 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8592031744 a8625586176 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586176 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8592031744 a8726249472 ((3,1),false) (by decide +kernel) (by decide +kernel) r216)
  · exact Or.inl (branch_weaken a8592031744 a9128902656 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902656 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8592031744 a10739515392 ((3,3),false) (by decide +kernel) (by decide +kernel) r206)
  · exact Or.inl (branch_weaken a8592031744 a8592031744 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031744 a42951770112 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42951770112) (by decide +kernel) (transport p5_42013 p4_0123 a8202 a42951770112 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8592031744 a146030985216 ((4,2),false) (by decide +kernel) (by decide +kernel) r192)
  · exact Or.inl (branch_weaken a8592031744 a558347845632 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845632 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a549756338176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,3),false)}

def a549756338184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,3),false)}

def a549756338304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,3),false)}

def a549756338688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,3),false)}

def a549756340224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,3),false)}

def a549756346368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,3),false)}

def a549756370944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,3),false)}

def a584116076544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false),((4,3),false)}

theorem r442 : RobS (insert first (PHP 5 4)) 3 (↑a549756338176 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549756338176 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338176 a549756338178 (by decide +kernel) r339)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338176 a549756338178 ((0,0),false) (by decide +kernel) (by decide +kernel) r339)
  · exact Or.inl (branch_weaken a549756338176 a549756338184 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549756338176 a549756338208 ((0,2),false) (by decide +kernel) (by decide +kernel) r326)
  · exact Or.inl (branch_weaken a549756338176 a549756338304 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756338688 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549756338178 a549756338688 (by decide +kernel) (by decide +kernel) r339))
  · exact Or.inl (branch_weaken a549756338176 a549756340224 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340224 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549756338176 a549756346368 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549756338208 a549756346368 (by decide +kernel) (by decide +kernel) r326))
  · exact Or.inl (branch_weaken a549756338176 a549756370944 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370944 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756469248 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756338176 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338176 a549758435328 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549764726784 ((2,3),false) (by decide +kernel) (by decide +kernel) r195)
  · exact Or.inl (branch_weaken a549756338176 a549789892608 ((3,0),false) (by decide +kernel) (by decide +kernel) r205)
  · exact Or.inl (branch_weaken a549756338176 a549890555904 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549756338176 a550293209088 ((3,2),false) (by decide +kernel) (by decide +kernel) r204)
  · exact Or.inl (branch_weaken a549756338176 a551903821824 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a558346272768 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549756338176 a584116076544 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584116076544) (by decide +kernel) (transport p5_42013 p4_1302 a522 a584116076544 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549756338176 a687195291648 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549756338176 a549756338176 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439477760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,2),false)}

def a137439477768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,2),false)}

def a137439477792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,2),false)}

def a137439478272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,2),false)}

def a137439479808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,2),false)}

def a137439485952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,2),false)}

def a137439510528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,2),false)}

def a171799216128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false),((4,2),false)}

theorem r443 : RobS (insert first (PHP 5 4)) 3 (↑a137439477760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137439477760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477760 a137439477762 (by decide +kernel) r340)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477760 a137439477762 ((0,0),false) (by decide +kernel) (by decide +kernel) r340)
  · exact Or.inl (branch_weaken a137439477760 a137439477768 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a137439477760 a137439477792 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477792 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439477760 a137439477888 ((0,3),false) (by decide +kernel) (by decide +kernel) r325)
  · exact Or.inl (branch_weaken a137439477760 a137439478272 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439477762 a137439478272 (by decide +kernel) (by decide +kernel) r340))
  · exact Or.inl (branch_weaken a137439477760 a137439479808 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479808 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a137439477760 a137439485952 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439485952 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439477760 a137439510528 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439477888 a137439510528 (by decide +kernel) (by decide +kernel) r325))
  · exact Or.inl (branch_weaken a137439477760 a137439608832 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439477760 a137439477760 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477760 a137441574912 ((2,2),false) (by decide +kernel) (by decide +kernel) r196)
  · exact Or.inl (branch_weaken a137439477760 a137447866368 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866368 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439477760 a137473032192 ((3,0),false) (by decide +kernel) (by decide +kernel) r214)
  · exact Or.inl (branch_weaken a137439477760 a137573695488 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a137439477760 a137976348672 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348672 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439477760 a139586961408 ((3,3),false) (by decide +kernel) (by decide +kernel) r207)
  · exact Or.inl (branch_weaken a137439477760 a146029412352 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412352 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a137439477760 a171799216128 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171799216128) (by decide +kernel) (transport p5_42013 p4_1203 a522 a171799216128 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137439477760 a137439477760 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477760 a687195291648 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) r386))

def a549755944960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,3),false)}

def a549755944962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,3),false)}

def a549755945088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,3),false)}

def a549755945472 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,3),false)}

def a549755947008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,3),false)}

def a549755953152 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,3),false)}

def a549755977728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,3),false)}

def a584115683328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,1),false),((4,3),false)}

theorem r444 : RobS (insert first (PHP 5 4)) 3 (↑a549755944960 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755944960 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755944960 a549755944962 (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755944960 a549755944962 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549755944968 ((0,1),false) (by decide +kernel) (by decide +kernel) r333)
  · exact Or.inl (branch_weaken a549755944960 a549755944992 ((0,2),false) (by decide +kernel) (by decide +kernel) r328)
  · exact Or.inl (branch_weaken a549755944960 a549755945088 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549755945472 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945472 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_41023 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549755947008 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755944968 a549755947008 (by decide +kernel) (by decide +kernel) r333))
  · exact Or.inl (branch_weaken a549755944960 a549755953152 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755944992 a549755953152 (by decide +kernel) (by decide +kernel) r328))
  · exact Or.inl (branch_weaken a549755944960 a549755977728 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977728 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549755944960 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944960 a549756469248 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549758042112 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042112 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549764333568 ((2,3),false) (by decide +kernel) (by decide +kernel) r197)
  · exact Or.inl (branch_weaken a549755944960 a549789499392 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549890162688 ((3,1),false) (by decide +kernel) (by decide +kernel) r211)
  · exact Or.inl (branch_weaken a549755944960 a550292815872 ((3,2),false) (by decide +kernel) (by decide +kernel) r213)
  · exact Or.inl (branch_weaken a549755944960 a551903428608 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a558345879552 ((4,0),false) (by decide +kernel) (by decide +kernel) r199)
  · exact Or.inl (branch_weaken a549755944960 a584115683328 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115683328) (by decide +kernel) (transport p5_42013 p4_1302 a8202 a584115683328 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549755944960 a687194898432 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898432 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755944960 a549755944960 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439084544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,2),false)}

def a137439084546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,2),false)}

def a137439084576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,2),false)}

def a137439085056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,2),false)}

def a137439086592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,2),false)}

def a137439092736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,2),false)}

def a137439117312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,2),false)}

def a171798822912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,1),false),((4,2),false)}

theorem r445 : RobS (insert first (PHP 5 4)) 3 (↑a137439084544 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137439084544 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439084544 a137439084546 (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439084544 a137439084546 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439084544 a137439084552 ((0,1),false) (by decide +kernel) (by decide +kernel) r334)
  · exact Or.inl (branch_weaken a137439084544 a137439084576 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084576 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439084544 a137439084672 ((0,3),false) (by decide +kernel) (by decide +kernel) r327)
  · exact Or.inl (branch_weaken a137439084544 a137439085056 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439085056 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_41023 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439084544 a137439086592 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439084552 a137439086592 (by decide +kernel) (by decide +kernel) r334))
  · exact Or.inl (branch_weaken a137439084544 a137439092736 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092736 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439084544 a137439117312 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439084672 a137439117312 (by decide +kernel) (by decide +kernel) r327))
  · exact Or.inl (branch_weaken a137439084544 a137439084544 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084544 a137439608832 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439084544 a137441181696 ((2,2),false) (by decide +kernel) (by decide +kernel) r198)
  · exact Or.inl (branch_weaken a137439084544 a137447473152 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473152 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439084544 a137472638976 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638976 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439084544 a137573302272 ((3,1),false) (by decide +kernel) (by decide +kernel) r217)
  · exact Or.inl (branch_weaken a137439084544 a137975955456 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955456 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137439084544 a139586568192 ((3,3),false) (by decide +kernel) (by decide +kernel) r208)
  · exact Or.inl (branch_weaken a137439084544 a146029019136 ((4,0),false) (by decide +kernel) (by decide +kernel) r200)
  · exact Or.inl (branch_weaken a137439084544 a171798822912 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171798822912) (by decide +kernel) (transport p5_42013 p4_1203 a8202 a171798822912 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a137439084544 a137439084544 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084544 a687194898432 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898432 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8590065664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false)}

def a8590065666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false)}

def a8590065672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false)}

def a8590065696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,0),false)}

def a8590065792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false)}

def a8590066176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,0),false)}

def a8590067712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,0),false)}

def a8590073856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,0),false)}

def a8590098432 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,0),false)}

def a42949804032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false),((4,1),false)}

theorem r446 : RobS (insert first (PHP 5 4)) 3 (↑a8590065664 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8590065664 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590065664 a8590065666 (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590065664 a8590065666 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8590065664 a8590065672 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8590065664 a8590065696 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065696 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8590065664 a8590065792 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8590065664 a8590066176 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590066176 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8590065664 a8590067712 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590067712 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8590065664 a8590073856 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073856 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8590065664 a8590098432 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098432 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8590065664 a8590065664 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590065664 a8590589952 ((2,1),false) (by decide +kernel) (by decide +kernel) r203)
  · exact Or.inl (branch_weaken a8590065664 a8592162816 ((2,2),false) (by decide +kernel) (by decide +kernel) r202)
  · exact Or.inl (branch_weaken a8590065664 a8598454272 ((2,3),false) (by decide +kernel) (by decide +kernel) r201)
  · exact Or.inl (branch_weaken a8590065664 a8623620096 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8590065664 a8724283392 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283392 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a8590065664 a9126936576 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936576 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a8590065664 a10737549312 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549312 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a8590065664 a8590065664 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590065664 a42949804032 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949804032) (by decide +kernel) (transport p5_42013 p4_0123 a522 a42949804032 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8590065664 a146029019136 ((4,2),false) (by decide +kernel) (by decide +kernel) r200)
  · exact Or.inl (branch_weaken a8590065664 a558345879552 ((4,3),false) (by decide +kernel) (by decide +kernel) r199)

def a8590458880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false)}

def a8590458882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false)}

def a8590458888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,0),false)}

def a8590459392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,0),false)}

def a8590460928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,0),false)}

def a8590467072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,0),false)}

def a8590491648 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,0),false)}

def a42950197248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,1),false)}

theorem r447 : RobS (insert first (PHP 5 4)) 3 (↑a8590458880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8590458880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590458880 a8590458882 (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r389))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590458880 a8590458882 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8590458880 a8590458888 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a8590458880 a8590458912 ((0,2),false) (by decide +kernel) (by decide +kernel) r330)
  · exact Or.inl (branch_weaken a8590458880 a8590459008 ((0,3),false) (by decide +kernel) (by decide +kernel) r329)
  · exact Or.inl (branch_weaken a8590458880 a8590459392 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459392 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8590458880 a8590460928 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590460928 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a8590458880 a8590467072 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8590458912 a8590467072 (by decide +kernel) (by decide +kernel) r330))
  · exact Or.inl (branch_weaken a8590458880 a8590491648 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8590459008 a8590491648 (by decide +kernel) (by decide +kernel) r329))
  · exact Or.inl (branch_weaken a8590458880 a8590589952 ((2,0),false) (by decide +kernel) (by decide +kernel) r203)
  · exact Or.inl (branch_weaken a8590458880 a8590458880 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458880 a8592556032 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8590458880 a8598847488 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847488 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8590458880 a8624013312 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8590458880 a8724676608 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676608 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a8590458880 a9127329792 ((3,2),false) (by decide +kernel) (by decide +kernel) r215)
  · exact Or.inl (branch_weaken a8590458880 a10737942528 ((3,3),false) (by decide +kernel) (by decide +kernel) r209)
  · exact Or.inl (branch_weaken a8590458880 a8590458880 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458880 a42950197248 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42950197248) (by decide +kernel) (transport p5_42013 p4_1023 a522 a42950197248 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8590458880 a146029412352 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412352 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a8590458880 a558346272768 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) r386))

#print axioms r447

end RUPResearch.KernelDominance7
