import KernelDominance6Node34

namespace RUPResearch.KernelDominance6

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

theorem r560 : RobS (insert first (PHP 5 4)) 3 (↑a537395200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a537395200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537395200 a537395202 (by decide +kernel) r430)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537395200 a537395202 ((0,0),false) (by decide +kernel) (by decide +kernel) r430)
  · exact Or.inl (branch_weaken a537395200 a537395208 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395208 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a537395200 a537395232 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395232 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537395200 a537395328 ((0,3),false) (by decide +kernel) (by decide +kernel) r390)
  · exact Or.inl (branch_weaken a537395200 a537395712 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537395202 a537395712 (by decide +kernel) (by decide +kernel) r430))
  · exact Or.inl (branch_weaken a537395200 a537397248 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397248 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a537395200 a537403392 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537403392 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537395200 a537427968 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537395328 a537427968 (by decide +kernel) (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a537395200 a537526272 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526272 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537395200 a537395200 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395200 a539492352 ((2,2),false) (by decide +kernel) (by decide +kernel) r290)
  · exact Or.inl (branch_weaken a537395200 a545783808 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783808 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537395200 a570949632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949632 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a537395200 a671612928 ((3,1),false) (by decide +kernel) (by decide +kernel) r265)
  · exact Or.inl (branch_weaken a537395200 a537395200 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395200 a2684878848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878848 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a537395200 a9127329792 ((4,0),false) (by decide +kernel) (by decide +kernel) r280)
  · exact Or.inl (branch_weaken a537395200 a34897133568 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897133568 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a537395200 a137976348672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348672 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537395200 a550293209088 ((4,3),false) (by decide +kernel) (by decide +kernel) r273)

def a35651584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false)}

def a35651586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false)}

def a35651616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,0),false)}

def a35652096 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,0),false)}

def a35653632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,0),false)}

def a35659776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,0),false)}

def a35684352 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,0),false)}

theorem r561 : RobS (insert first (PHP 5 4)) 3 (↑a35651584 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a35651584 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35651584 a35651586 (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35651584 a35651586 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a35651584 a35651592 ((0,1),false) (by decide +kernel) (by decide +kernel) r423)
  · exact Or.inl (branch_weaken a35651584 a35651616 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651616 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a35651712 ((0,3),false) (by decide +kernel) (by decide +kernel) r391)
  · exact Or.inl (branch_weaken a35651584 a35652096 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35652096 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a35651584 a35653632 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35651592 a35653632 (by decide +kernel) (by decide +kernel) r423))
  · exact Or.inl (branch_weaken a35651584 a35659776 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659776 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a35684352 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35651712 a35684352 (by decide +kernel) (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a35651584 a35782656 ((2,0),false) (by decide +kernel) (by decide +kernel) r297)
  · exact Or.inl (branch_weaken a35651584 a36175872 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a35651584 a35651584 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651584 a44040192 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040192 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a35651584 a35651584 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651584 a169869312 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a572522496 ((3,2),false) (by decide +kernel) (by decide +kernel) r266)
  · exact Or.inl (branch_weaken a35651584 a2183135232 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a8625586176 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586176 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a35651584 a34395389952 ((4,1),false) (by decide +kernel) (by decide +kernel) r278)
  · exact Or.inl (branch_weaken a35651584 a137474605056 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605056 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a35651584 a549791465472 ((4,3),false) (by decide +kernel) (by decide +kernel) r274)

def a34078720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false)}

def a34078722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false)}

def a34078728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false)}

def a34079232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false)}

def a34080768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false)}

def a34086912 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false)}

def a34111488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false)}

theorem r562 : RobS (insert first (PHP 5 4)) 3 (↑a34078720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34078720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34078720 a34078722 (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34078720 a34078722 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a34078720 a34078728 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34078720 a34078752 ((0,2),false) (by decide +kernel) (by decide +kernel) r422)
  · exact Or.inl (branch_weaken a34078720 a34078848 ((0,3),false) (by decide +kernel) (by decide +kernel) r392)
  · exact Or.inl (branch_weaken a34078720 a34079232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34079232 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a34078720 a34080768 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34080768 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34078720 a34086912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34078752 a34086912 (by decide +kernel) (by decide +kernel) r422))
  · exact Or.inl (branch_weaken a34078720 a34111488 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34078848 a34111488 (by decide +kernel) (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a34078720 a34209792 ((2,0),false) (by decide +kernel) (by decide +kernel) r298)
  · exact Or.inl (branch_weaken a34078720 a34078720 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078720 a36175872 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a34078720 a42467328 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a34078720 a34078720 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078720 a168296448 ((3,1),false) (by decide +kernel) (by decide +kernel) r267)
  · exact Or.inl (branch_weaken a34078720 a570949632 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949632 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34078720 a2181562368 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34078720 a8624013312 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a34078720 a34393817088 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817088 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34078720 a137473032192 ((4,2),false) (by decide +kernel) (by decide +kernel) r282)
  · exact Or.inl (branch_weaken a34078720 a549789892608 ((4,3),false) (by decide +kernel) (by decide +kernel) r275)

def a33685504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false)}

def a33685506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false)}

def a33685512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false)}

def a33685536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false)}

def a33685632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false)}

def a33686016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false)}

def a33687552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false)}

def a33693696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false)}

def a33718272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false)}

theorem r563 : RobS (insert first (PHP 5 4)) 3 (↑a33685504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33685504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33685504 a33685506 (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33685504 a33685506 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33685504 a33685512 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33685504 a33685536 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685536 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33685504 a33685632 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33685504 a33686016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33686016 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33685504 a33687552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33687552 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33685504 a33693696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693696 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33685504 a33718272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718272 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a33685504 a33685504 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33685504 a34209792 ((2,1),false) (by decide +kernel) (by decide +kernel) r298)
  · exact Or.inl (branch_weaken a33685504 a35782656 ((2,2),false) (by decide +kernel) (by decide +kernel) r297)
  · exact Or.inl (branch_weaken a33685504 a42074112 ((2,3),false) (by decide +kernel) (by decide +kernel) r294)
  · exact Or.inl (branch_weaken a33685504 a33685504 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33685504 a167903232 ((3,1),false) (by decide +kernel) (by decide +kernel) r284)
  · exact Or.inl (branch_weaken a33685504 a570556416 ((3,2),false) (by decide +kernel) (by decide +kernel) r283)
  · exact Or.inl (branch_weaken a33685504 a2181169152 ((3,3),false) (by decide +kernel) (by decide +kernel) r276)
  · exact Or.inl (branch_weaken a33685504 a8623620096 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33685504 a34393423872 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393423872 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a33685504 a137472638976 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638976 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a33685504 a549789499392 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) r479))

def a2147614720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false)}

def a2147614722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,3),false)}

def a2147614848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,3),false)}

def a2147615232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,3),false)}

def a2147616768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,3),false)}

def a2147622912 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,3),false)}

def a2147647488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,3),false)}

theorem r564 : RobS (insert first (PHP 5 4)) 3 (↑a2147614720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147614720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614720 a2147614722 (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614720 a2147614722 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147614720 a2147614728 ((0,1),false) (by decide +kernel) (by decide +kernel) r425)
  · exact Or.inl (branch_weaken a2147614720 a2147614752 ((0,2),false) (by decide +kernel) (by decide +kernel) r406)
  · exact Or.inl (branch_weaken a2147614720 a2147614848 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147615232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615232 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147614720 a2147616768 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147614728 a2147616768 (by decide +kernel) (by decide +kernel) r425))
  · exact Or.inl (branch_weaken a2147614720 a2147622912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147614752 a2147622912 (by decide +kernel) (by decide +kernel) r406))
  · exact Or.inl (branch_weaken a2147614720 a2147647488 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2147614720 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614720 a2148139008 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2149711872 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711872 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147614720 a2156003328 ((2,3),false) (by decide +kernel) (by decide +kernel) r291)
  · exact Or.inl (branch_weaken a2147614720 a2181169152 ((3,0),false) (by decide +kernel) (by decide +kernel) r276)
  · exact Or.inl (branch_weaken a2147614720 a2281832448 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147614720 a2684485632 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485632 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147614720 a2147614720 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614720 a10737549312 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549312 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2147614720 a36507353088 ((4,1),false) (by decide +kernel) (by decide +kernel) r271)
  · exact Or.inl (branch_weaken a2147614720 a139586568192 ((4,2),false) (by decide +kernel) (by decide +kernel) r269)
  · exact Or.inl (branch_weaken a2147614720 a551903428608 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a537001984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false)}

def a537001986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,2),false)}

def a537002016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,2),false)}

def a537002496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,2),false)}

def a537004032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,2),false)}

def a537010176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,2),false)}

def a537034752 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,2),false)}

theorem r565 : RobS (insert first (PHP 5 4)) 3 (↑a537001984 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a537001984 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537001984 a537001986 (by decide +kernel) (cube_mono a537001986 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537001984 a537001986 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001986 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a537001984 a537001992 ((0,1),false) (by decide +kernel) (by decide +kernel) r426)
  · exact Or.inl (branch_weaken a537001984 a537002016 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002016 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537001984 a537002112 ((0,3),false) (by decide +kernel) (by decide +kernel) r393)
  · exact Or.inl (branch_weaken a537001984 a537002496 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002496 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a537001984 a537004032 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537001992 a537004032 (by decide +kernel) (by decide +kernel) r426))
  · exact Or.inl (branch_weaken a537001984 a537010176 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537010176 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537001984 a537034752 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537002112 a537034752 (by decide +kernel) (by decide +kernel) r393))
  · exact Or.inl (branch_weaken a537001984 a537001984 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001984 a537526272 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526272 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537001984 a539099136 ((2,2),false) (by decide +kernel) (by decide +kernel) r292)
  · exact Or.inl (branch_weaken a537001984 a545390592 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390592 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537001984 a570556416 ((3,0),false) (by decide +kernel) (by decide +kernel) r283)
  · exact Or.inl (branch_weaken a537001984 a671219712 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219712 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a537001984 a537001984 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001984 a2684485632 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485632 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a537001984 a9126936576 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936576 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a537001984 a34896740352 ((4,1),false) (by decide +kernel) (by decide +kernel) r281)
  · exact Or.inl (branch_weaken a537001984 a137975955456 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955456 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a537001984 a550292815872 ((4,3),false) (by decide +kernel) (by decide +kernel) r279)

def a134348800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false)}

def a134348802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false)}

def a134348808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false)}

def a134349312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false)}

def a134350848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false)}

def a134356992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false)}

def a134381568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false)}

theorem r566 : RobS (insert first (PHP 5 4)) 3 (↑a134348800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134348800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348800 a134348802 (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348800 a134348802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134348800 a134348808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134348800 a134348832 ((0,2),false) (by decide +kernel) (by decide +kernel) r424)
  · exact Or.inl (branch_weaken a134348800 a134348928 ((0,3),false) (by decide +kernel) (by decide +kernel) r394)
  · exact Or.inl (branch_weaken a134348800 a134349312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349312 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134348800 a134350848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350848 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134348800 a134356992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134348832 a134356992 (by decide +kernel) (by decide +kernel) r424))
  · exact Or.inl (branch_weaken a134348800 a134381568 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134348928 a134381568 (by decide +kernel) (by decide +kernel) r394))
  · exact Or.inl (branch_weaken a134348800 a134348800 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348800 a134873088 ((2,1),false) (by decide +kernel) (by decide +kernel) r296)
  · exact Or.inl (branch_weaken a134348800 a136445952 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445952 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134348800 a142737408 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134348800 a167903232 ((3,0),false) (by decide +kernel) (by decide +kernel) r284)
  · exact Or.inl (branch_weaken a134348800 a134348800 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348800 a671219712 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219712 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134348800 a2281832448 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134348800 a8724283392 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283392 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a134348800 a34494087168 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494087168 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a134348800 a137573302272 ((4,2),false) (by decide +kernel) (by decide +kernel) r286)
  · exact Or.inl (branch_weaken a134348800 a549890162688 ((4,3),false) (by decide +kernel) (by decide +kernel) r285)

def a549755814016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,3),false)}

def a549755814528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,3),false)}

def a549755816064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,3),false)}

def a549755822208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,3),false)}

def a549755846784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,3),false)}

theorem r567 : RobS (insert first (PHP 5 4)) 3 (↑a549755814016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755814016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814016 a549755814018 (by decide +kernel) r317)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814016 a549755814018 ((0,0),false) (by decide +kernel) (by decide +kernel) r317)
  · exact Or.inl (branch_weaken a549755814016 a549755814024 ((0,1),false) (by decide +kernel) (by decide +kernel) r316)
  · exact Or.inl (branch_weaken a549755814016 a549755814048 ((0,2),false) (by decide +kernel) (by decide +kernel) r314)
  · exact Or.inl (branch_weaken a549755814016 a549755814016 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814016 a549755814528 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814528 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549755814016 a549755816064 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816064 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549755814016 a549755822208 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822208 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549755814016 a549755846784 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846784 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549755945088 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549756338304 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549757911168 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911168 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549764202624 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549755814016 a549789368448 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549890031744 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a550292684928 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a551903297664 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549755814016 a558345748608 ((4,0),false) (by decide +kernel) (by decide +kernel) r301)
  · exact Or.inl (branch_weaken a549755814016 a584115552384 ((4,1),false) (by decide +kernel) (by decide +kernel) r300)
  · exact Or.inl (branch_weaken a549755814016 a687194767488 ((4,2),false) (by decide +kernel) (by decide +kernel) r299)
  · exact Or.inl (branch_weaken a549755814016 a549755814016 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,2),false)}

def a137438953602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,2),false)}

def a137438953608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,2),false)}

def a137438954112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,2),false)}

def a137438955648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,2),false)}

def a137438961792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,2),false)}

def a137438986368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,2),false)}

theorem r568 : RobS (insert first (PHP 5 4)) 3 (↑a137438953600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953600 a137438953602 (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953600 a137438953602 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953600 a137438953608 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953600 a137438953632 ((0,2),false) (by decide +kernel) (by decide +kernel) r315)
  · exact Or.inl (branch_weaken a137438953600 a137438953600 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953600 a137438954112 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438986242 a137438954112 (by decide +kernel) (by decide +kernel) r449))
  · exact Or.inl (branch_weaken a137438953600 a137438955648 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438986248 a137438955648 (by decide +kernel) (by decide +kernel) r448))
  · exact Or.inl (branch_weaken a137438953600 a137438961792 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961792 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953600 a137438986368 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a137439084672 ((2,0),false) (by decide +kernel) (by decide +kernel) r383)
  · exact Or.inl (branch_weaken a137438953600 a137439477888 ((2,1),false) (by decide +kernel) (by decide +kernel) r381)
  · exact Or.inl (branch_weaken a137438953600 a137441050752 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050752 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953600 a137447342208 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342208 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a137472508032 ((3,0),false) (by decide +kernel) (by decide +kernel) r308)
  · exact Or.inl (branch_weaken a137438953600 a137573171328 ((3,1),false) (by decide +kernel) (by decide +kernel) r307)
  · exact Or.inl (branch_weaken a137438953600 a137975824512 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824512 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137438953600 a139586437248 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437248 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a146028888192 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888192 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a171798691968 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691968 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a137438953600 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953600 a687194767488 ((4,3),false) (by decide +kernel) (by decide +kernel) r299)

def a34359738496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false)}

def a34359738498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false)}

def a34359738528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,1),false)}

def a34359739008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,1),false)}

def a34359740544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,1),false)}

def a34359746688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,1),false)}

def a34359771264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,1),false)}

theorem r569 : RobS (insert first (PHP 5 4)) 3 (↑a34359738496 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34359738496 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738496 a34359738498 (by decide +kernel) (cube_mono a34359738498 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738496 a34359738498 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738498 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738496 a34359738504 ((0,1),false) (by decide +kernel) (by decide +kernel) r326)
  · exact Or.inl (branch_weaken a34359738496 a34359738528 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738528 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738496 a34359738496 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738496 a34359739008 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359771138 a34359739008 (by decide +kernel) (by decide +kernel) r451))
  · exact Or.inl (branch_weaken a34359738496 a34359740544 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740544 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738496 a34359746688 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359771168 a34359746688 (by decide +kernel) (by decide +kernel) r443))
  · exact Or.inl (branch_weaken a34359738496 a34359771264 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771264 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738496 a34359869568 ((2,0),false) (by decide +kernel) (by decide +kernel) r386)
  · exact Or.inl (branch_weaken a34359738496 a34360262784 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262784 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738496 a34361835648 ((2,2),false) (by decide +kernel) (by decide +kernel) r371)
  · exact Or.inl (branch_weaken a34359738496 a34368127104 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127104 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738496 a34393292928 ((3,0),false) (by decide +kernel) (by decide +kernel) r310)
  · exact Or.inl (branch_weaken a34359738496 a34493956224 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956224 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34359738496 a34896609408 ((3,2),false) (by decide +kernel) (by decide +kernel) r302)
  · exact Or.inl (branch_weaken a34359738496 a36507222144 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222144 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738496 a42949673088 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673088 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738496 a34359738496 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738496 a171798691968 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691968 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738496 a584115552384 ((4,3),false) (by decide +kernel) (by decide +kernel) r300)

def a8589934720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false)}

def a8589934728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false)}

def a8589934752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,0),false)}

def a8589935232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,0),false)}

def a8589936768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,0),false)}

def a8589942912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,0),false)}

def a8589967488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,0),false)}

theorem r570 : RobS (insert first (PHP 5 4)) 3 (↑a8589934720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934720 a8589934722 (by decide +kernel) r327)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934720 a8589934722 ((0,0),false) (by decide +kernel) (by decide +kernel) r327)
  · exact Or.inl (branch_weaken a8589934720 a8589934728 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934720 a8589934752 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934752 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934720 a8589934720 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934720 a8589935232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935232 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934720 a8589936768 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589967368 a8589936768 (by decide +kernel) (by decide +kernel) r450))
  · exact Or.inl (branch_weaken a8589934720 a8589942912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589967392 a8589942912 (by decide +kernel) (by decide +kernel) r444))
  · exact Or.inl (branch_weaken a8589934720 a8589967488 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8590065792 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934720 a8590459008 ((2,1),false) (by decide +kernel) (by decide +kernel) r385)
  · exact Or.inl (branch_weaken a8589934720 a8592031872 ((2,2),false) (by decide +kernel) (by decide +kernel) r372)
  · exact Or.inl (branch_weaken a8589934720 a8598323328 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8623489152 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8589934720 a8724152448 ((3,1),false) (by decide +kernel) (by decide +kernel) r309)
  · exact Or.inl (branch_weaken a8589934720 a9126805632 ((3,2),false) (by decide +kernel) (by decide +kernel) r303)
  · exact Or.inl (branch_weaken a8589934720 a10737418368 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8589934720 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934720 a42949673088 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673088 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a146028888192 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888192 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a558345748608 ((4,3),false) (by decide +kernel) (by decide +kernel) r301)

def a2147483776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false)}

def a2147484288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,3),false)}

def a2147485824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,3),false)}

def a2147491968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,3),false)}

def a2147516544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,3),false)}

theorem r571 : RobS (insert first (PHP 5 4)) 3 (↑a2147483776 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483776 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483776 a2147483778 (by decide +kernel) r336)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483776 a2147483778 ((0,0),false) (by decide +kernel) (by decide +kernel) r336)
  · exact Or.inl (branch_weaken a2147483776 a2147483784 ((0,1),false) (by decide +kernel) (by decide +kernel) r335)
  · exact Or.inl (branch_weaken a2147483776 a2147483808 ((0,2),false) (by decide +kernel) (by decide +kernel) r334)
  · exact Or.inl (branch_weaken a2147483776 a2147483776 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483776 a2147484288 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484288 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a2147483776 a2147485824 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485824 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a2147483776 a2147491968 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491968 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a2147483776 a2147516544 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516544 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2147614848 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2148008064 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2149580928 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580928 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2155872384 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a2147483776 a2181038208 ((3,0),false) (by decide +kernel) (by decide +kernel) r306)
  · exact Or.inl (branch_weaken a2147483776 a2281701504 ((3,1),false) (by decide +kernel) (by decide +kernel) r305)
  · exact Or.inl (branch_weaken a2147483776 a2684354688 ((3,2),false) (by decide +kernel) (by decide +kernel) r304)
  · exact Or.inl (branch_weaken a2147483776 a2147483776 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483776 a10737418368 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a36507222144 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222144 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a139586437248 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437248 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a551903297664 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))

def a536871040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false)}

def a536871042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false)}

def a536871048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false)}

def a536871552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,2),false)}

def a536873088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,2),false)}

def a536879232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,2),false)}

def a536903808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,2),false)}

theorem r572 : RobS (insert first (PHP 5 4)) 3 (↑a536871040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536871040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536871040 a536871042 (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536871040 a536871042 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536871040 a536871048 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871048 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536871040 a536871072 ((0,2),false) (by decide +kernel) (by decide +kernel) r362)
  · exact Or.inl (branch_weaken a536871040 a536871040 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871040 a536871552 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536903682 a536871552 (by decide +kernel) (by decide +kernel) r456))
  · exact Or.inl (branch_weaken a536871040 a536873088 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536903688 a536873088 (by decide +kernel) (by decide +kernel) r453))
  · exact Or.inl (branch_weaken a536871040 a536879232 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879232 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536871040 a536903808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903808 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536871040 a537002112 ((2,0),false) (by decide +kernel) (by decide +kernel) r393)
  · exact Or.inl (branch_weaken a536871040 a537395328 ((2,1),false) (by decide +kernel) (by decide +kernel) r390)
  · exact Or.inl (branch_weaken a536871040 a538968192 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968192 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536871040 a545259648 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259648 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536871040 a570425472 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425472 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536871040 a671088768 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536871040 a536871040 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871040 a2684354688 ((3,3),false) (by decide +kernel) (by decide +kernel) r304)
  · exact Or.inl (branch_weaken a536871040 a9126805632 ((4,0),false) (by decide +kernel) (by decide +kernel) r303)
  · exact Or.inl (branch_weaken a536871040 a34896609408 ((4,1),false) (by decide +kernel) (by decide +kernel) r302)
  · exact Or.inl (branch_weaken a536871040 a137975824512 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824512 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a536871040 a550292684928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a134217856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false)}

def a134217858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false)}

def a134217888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false)}

def a134218368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false)}

def a134219904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false)}

def a134226048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false)}

def a134250624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false)}

theorem r573 : RobS (insert first (PHP 5 4)) 3 (↑a134217856 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217856 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217856 a134217858 (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217856 a134217858 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217856 a134217864 ((0,1),false) (by decide +kernel) (by decide +kernel) r363)
  · exact Or.inl (branch_weaken a134217856 a134217888 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217888 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217856 a134217856 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217856 a134218368 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134250498 a134218368 (by decide +kernel) (by decide +kernel) r457))
  · exact Or.inl (branch_weaken a134217856 a134219904 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219904 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217856 a134226048 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134250528 a134226048 (by decide +kernel) (by decide +kernel) r452))
  · exact Or.inl (branch_weaken a134217856 a134250624 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250624 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134348928 ((2,0),false) (by decide +kernel) (by decide +kernel) r394)
  · exact Or.inl (branch_weaken a134217856 a134742144 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217856 a136315008 ((2,2),false) (by decide +kernel) (by decide +kernel) r389)
  · exact Or.inl (branch_weaken a134217856 a142606464 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a167772288 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134217856 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217856 a671088768 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a2281701504 ((3,3),false) (by decide +kernel) (by decide +kernel) r305)
  · exact Or.inl (branch_weaken a134217856 a8724152448 ((4,0),false) (by decide +kernel) (by decide +kernel) r309)
  · exact Or.inl (branch_weaken a134217856 a34493956224 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956224 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a134217856 a137573171328 ((4,2),false) (by decide +kernel) (by decide +kernel) r307)
  · exact Or.inl (branch_weaken a134217856 a549890031744 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a33554560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false)}

def a33554568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false)}

def a33554592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false)}

def a33555072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false)}

def a33556608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false)}

def a33562752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false)}

def a33587328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false)}

theorem r574 : RobS (insert first (PHP 5 4)) 3 (↑a33554560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554560 a33554562 (by decide +kernel) r364)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554560 a33554562 ((0,0),false) (by decide +kernel) (by decide +kernel) r364)
  · exact Or.inl (branch_weaken a33554560 a33554568 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554560 a33554592 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554592 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554560 a33554560 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554560 a33555072 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555072 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554560 a33556608 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33587208 a33556608 (by decide +kernel) (by decide +kernel) r455))
  · exact Or.inl (branch_weaken a33554560 a33562752 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33587232 a33562752 (by decide +kernel) (by decide +kernel) r454))
  · exact Or.inl (branch_weaken a33554560 a33587328 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587328 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a33685632 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554560 a34078848 ((2,1),false) (by decide +kernel) (by decide +kernel) r392)
  · exact Or.inl (branch_weaken a33554560 a35651712 ((2,2),false) (by decide +kernel) (by decide +kernel) r391)
  · exact Or.inl (branch_weaken a33554560 a41943168 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a33554560 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554560 a167772288 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a570425472 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425472 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a2181038208 ((3,3),false) (by decide +kernel) (by decide +kernel) r306)
  · exact Or.inl (branch_weaken a33554560 a8623489152 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a33554560 a34393292928 ((4,1),false) (by decide +kernel) (by decide +kernel) r310)
  · exact Or.inl (branch_weaken a33554560 a137472508032 ((4,2),false) (by decide +kernel) (by decide +kernel) r308)
  · exact Or.inl (branch_weaken a33554560 a549789368448 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a549755813920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,3),false)}

def a549755813922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,3),false)}

def a549755813928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,3),false)}

def a549755814432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,3),false)}

def a549755815968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,3),false)}

def a549755822112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,3),false)}

def a549755846688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,3),false)}

theorem r575 : RobS (insert first (PHP 5 4)) 3 (↑a549755813920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813920 a549755813922 (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813920 a549755813922 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813920 a549755813928 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813920 a549755813920 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813920 a549755814048 ((0,3),false) (by decide +kernel) (by decide +kernel) r314)
  · exact Or.inl (branch_weaken a549755813920 a549755814432 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755822082 a549755814432 (by decide +kernel) (by decide +kernel) r462))
  · exact Or.inl (branch_weaken a549755813920 a549755815968 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755822088 a549755815968 (by decide +kernel) (by decide +kernel) r461))
  · exact Or.inl (branch_weaken a549755813920 a549755822112 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822112 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a549755846688 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846688 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813920 a549755944992 ((2,0),false) (by decide +kernel) (by decide +kernel) r384)
  · exact Or.inl (branch_weaken a549755813920 a549756338208 ((2,1),false) (by decide +kernel) (by decide +kernel) r382)
  · exact Or.inl (branch_weaken a549755813920 a549757911072 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911072 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a549764202528 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202528 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813920 a549789368352 ((3,0),false) (by decide +kernel) (by decide +kernel) r349)
  · exact Or.inl (branch_weaken a549755813920 a549890031648 ((3,1),false) (by decide +kernel) (by decide +kernel) r347)
  · exact Or.inl (branch_weaken a549755813920 a550292684832 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684832 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a551903297568 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297568 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549755813920 a558345748512 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748512 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a584115552288 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552288 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a687194767392 ((4,2),false) (by decide +kernel) (by decide +kernel) r311)
  · exact Or.inl (branch_weaken a549755813920 a549755813920 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r575

end RUPResearch.KernelDominance6
