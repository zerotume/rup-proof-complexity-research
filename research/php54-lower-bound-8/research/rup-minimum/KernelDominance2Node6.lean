import KernelDominance2Node5

namespace RUPResearch.KernelDominance2

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2281701376 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false)}

def a2281701378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false)}

def a2281701408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false)}

def a2281701888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false)}

def a2281703424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false)}

def a2281709568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false)}

def a2281734144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false)}

def a2281832448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false)}

def a2282225664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false)}

def a2283798528 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false)}

def a2290089984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false)}

def a36641439744 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false)}

def a139720654848 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,2),false)}

def a140024750112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r96 : RobS (insert first (PHP 5 4)) 3 (↑a2281701376 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2281701376 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701376 a2281701378 (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r85))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701376 a2281701378 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a2281701376 a2281701384 ((0,1),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a2281701376 a2281701408 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701408 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2281701504 ((0,3),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a2281701376 a2281701888 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701888 a11425415682 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a2281701376 a2281703424 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2281701384 a2281703424 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a2281701376 a2281709568 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709568 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2281734144 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2281701504 a2281734144 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a2281701376 a2281832448 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a2281701376 a2282225664 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2281701384 a2282225664 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a2281701376 a2283798528 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798528 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_32014 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2290089984 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2281701504 a2290089984 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a2281701376 a140024750112 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2281701376 a2281701376 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701376 a11425415682 ((3,2),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a2281701376 a2281701376 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701376 a10871635968 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635968 a11425415682 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a2281701376 a36641439744 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36641439744) (by decide +kernel) (transport p5_34012 p4_1302 a522 a36641439744 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2281701376 a139720654848 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a139720654848) (by decide +kernel) (transport p5_34012 p4_1320 a8202 a139720654848 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2281701376 a552037515264 ((4,3),false) (by decide +kernel) (by decide +kernel) r34)

def a167772160 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false)}

def a167772192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false)}

def a167772288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false)}

def a167772672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false)}

def a167774208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false)}

def a167780352 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false)}

def a167804928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false)}

def a167903232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false)}

def a168296448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false)}

def a169869312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false)}

def a176160768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false)}

def a34527510528 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false)}

def a137606725632 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,2),false)}

theorem r97 : RobS (insert first (PHP 5 4)) 3 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772160 a167772162 (by decide +kernel) r56)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772160 a167772162 ((0,0),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a167772160 a167772168 ((0,1),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a167772160 a167772192 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772162 a167772672 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a167772160 a167774208 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772168 a167774208 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a167772160 a167780352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167804928 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167903232 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a167772162 a167903232 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a167772160 a168296448 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a167772168 a168296448 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a167772160 a169869312 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_32014 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a176160768 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_32014 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a551542620288 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a167772160 a140024750112 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a167772160 a8757706752 ((4,0),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a167772160 a34527510528 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34527510528) (by decide +kernel) (transport p5_34012 p4_1023 a522 a34527510528 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a167772160 a137606725632 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137606725632) (by decide +kernel) (transport p5_34012 p4_0123 a8202 a137606725632 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a167772160 a549923586048 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2181038080 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false)}

def a2181038088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false)}

def a2181038112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false)}

def a2181038592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false)}

def a2181040128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false)}

def a2181046272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false)}

def a2181070848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false)}

def a2181169152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false)}

def a2181562368 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false)}

def a2183135232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false)}

def a2189426688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false)}

def a36540776448 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,1),false)}

def a37145282568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a139619991552 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,2),false)}

theorem r98 : RobS (insert first (PHP 5 4)) 3 (↑a2181038080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2181038080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038080 a2181038082 (by decide +kernel) r51)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038080 a2181038082 ((0,0),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a2181038080 a2181038088 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2181038112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038112 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2181038208 ((0,3),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a2181038080 a2181038592 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2181038082 a2181038592 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2181038080 a2181040128 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040128 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31024 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2181046272 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046272 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2181070848 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2181038208 a2181070848 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2181038080 a2181169152 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2181038082 a2181169152 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2181038080 a2181562368 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_32014 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2183135232 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_32014 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2189426688 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2181038208 a2189426688 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a2181038080 a2181038080 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038080 a140024750112 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2181038080 a37145282568 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2181038080 a2181038080 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038080 a10770972672 ((4,0),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a2181038080 a36540776448 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36540776448) (by decide +kernel) (transport p5_34012 p4_0312 a8202 a36540776448 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2181038080 a139619991552 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a139619991552) (by decide +kernel) (transport p5_34012 p4_0321 a8202 a139619991552 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2181038080 a551936851968 ((4,3),false) (by decide +kernel) (by decide +kernel) r35)

def a549755814016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,3),false)}

def a549755814048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,3),false)}

def a549755814528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,3),false)}

def a549755816064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,3),false)}

def a549755822208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,3),false)}

def a549755846784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,3),false)}

def a549755945088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,3),false)}

def a549756338304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,3),false)}

def a549757911168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,3),false)}

def a549764202624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,3),false)}

def a550292684928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,3),false)}

def a584115552384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false),((4,3),false)}

def a687194767488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,2),false),((4,3),false)}

theorem r99 : RobS (insert first (PHP 5 4)) 3 (↑a549755814016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755814016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814016 a549755814018 (by decide +kernel) r41)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814016 a549755814018 ((0,0),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a549755814016 a549755814024 ((0,1),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a549755814016 a549755814048 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a549755814024 a549755814048 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a549755814016 a549755814016 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814016 a549755814528 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814528 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a549755816064 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816064 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a549755822208 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822208 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a549755846784 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846784 a551910277248 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719018 a551910277248 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a549755945088 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719018 a551910277248 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a549756338304 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719018 a551910277248 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a549757911168 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911168 a551910277248 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a551911719018 a551910277248 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a549764202624 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a549789368448 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549890031744 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a550292684928 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0213 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a551903297664 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a549755814016 a558345748608 ((4,0),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a549755814016 a584115552384 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115552384) (by decide +kernel) (transport p5_40123 p4_3102 a522 a584115552384 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549755814016 a687194767488 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a687194767488) (by decide +kernel) (transport p5_40123 p4_3201 a522 a687194767488 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549755814016 a549755814016 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8589934720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false)}

def a8589934728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false)}

def a8589934752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,0),false)}

def a8589935232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,0),false)}

def a8589936768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,0),false)}

def a8589942912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,0),false)}

def a8589967488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,0),false)}

def a8590065792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false)}

def a8590459008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false)}

def a8592031872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false)}

def a8598323328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,0),false)}

def a9126805632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false)}

def a42949673088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,1),false)}

def a146028888192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,2),false)}

theorem r100 : RobS (insert first (PHP 5 4)) 3 (↑a8589934720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934720 a8589934722 (by decide +kernel) r42)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934720 a8589934722 ((0,0),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a8589934720 a8589934728 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934720 a8589934752 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934752 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934720 a8589934720 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934720 a8589935232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935232 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934720 a8589936768 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589967368 a8589936768 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a8589934720 a8589942912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8589967368 a8589942912 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a8589934720 a8589967488 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8590065792 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934720 a8590459008 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8589967368 a8590459008 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a8589934720 a8592031872 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8589967368 a8592031872 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a8589934720 a8598323328 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40213 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8623489152 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934720 a8724152448 ((3,1),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a8589934720 a9126805632 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8724152448 a9126805632 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a8589934720 a10737418368 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8589934720 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934720 a42949673088 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949673088) (by decide +kernel) (transport p5_40123 p4_0132 a8202 a42949673088 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8589934720 a146028888192 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a146028888192) (by decide +kernel) (transport p5_40123 p4_0231 a8202 a146028888192 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8589934720 a558345748608 ((4,3),false) (by decide +kernel) (by decide +kernel) r38)

def a549755813896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,3),false)}

def a549755813898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,3),false)}

def a549755813928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,3),false)}

def a549755814408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,3),false)}

def a549755815944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,3),false)}

def a549755846664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,3),false)}

def a549755944968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,3),false)}

def a549756338184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,3),false)}

def a549757911048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,3),false)}

def a549764202504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,3),false)}

def a584115552264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false),((4,3),false)}

def a687194767368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false),((4,3),false)}

theorem r101 : RobS (insert first (PHP 5 4)) 3 (↑a549755813896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813896 a549755813898 (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r86))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813896 a549755813898 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813896 a549755813896 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813896 a549755813928 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813896 a549755814024 ((0,3),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a549755813896 a549755814408 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755815938 a549755814408 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549755813896 a549755815944 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a549755822088 ((1,2),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a549755813896 a549755846664 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846664 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813896 a549755944968 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a549755815938 a549755944968 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549755813896 a549756338184 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40213 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a549757911048 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a549755822088 a549757911048 (by decide +kernel) (by decide +kernel) r71))
  · exact Or.inl (branch_weaken a549755813896 a549764202504 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813896 a549789368328 ((3,0),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a549755813896 a549890031624 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a550292684808 ((3,2),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a549755813896 a551903297544 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813896 a558345748488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813896 a584115552264 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115552264) (by decide +kernel) (transport p5_40123 p4_1302 a522 a584115552264 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549755813896 a687194767368 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a687194767368) (by decide +kernel) (transport p5_40123 p4_2310 a8202 a687194767368 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549755813896 a549755813896 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755813890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,3),false)}

def a549755813922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,3),false)}

def a549755814402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,3),false)}

def a549755822082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,3),false)}

def a549755846658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,3),false)}

def a549755944962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,3),false)}

def a549756338178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,3),false)}

def a549757911042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,3),false)}

def a549764202498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,3),false)}

def a550292684802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,3),false)}

def a584115552258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false),((4,3),false)}

def a687194767362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false),((4,3),false)}

theorem r102 : RobS (insert first (PHP 5 4)) 3 (↑a549755813890 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813890 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813890 a549755813898 (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r86))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813890 a549755813890 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813890 a549755813898 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813890 a549755813922 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813890 a549755814018 ((0,3),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a549755813890 a549755814402 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549755815938 ((1,1),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a549755813890 a549755822082 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a549755815938 a549755822082 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549755813890 a549755846658 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846658 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813890 a549755944962 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40213 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549756338178 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a549755815938 a549756338178 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549755813890 a549757911042 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a549755815938 a549757911042 (by decide +kernel) (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549755813890 a549764202498 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813890 a549789368322 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549890031618 ((3,1),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a549755813890 a550292684802 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a549890031618 a550292684802 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a549755813890 a551903297538 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755813890 a558345748482 ((4,0),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a549755813890 a584115552258 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115552258) (by decide +kernel) (transport p5_40123 p4_1302 a8202 a584115552258 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549755813890 a687194767362 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a687194767362) (by decide +kernel) (transport p5_40123 p4_2301 a8202 a687194767362 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549755813890 a549755813890 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8589934594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false)}

def a8589934626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false)}

def a8589935106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false)}

def a8589936642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false)}

def a8589942786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false)}

def a8589967362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false)}

def a8590065666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false)}

def a8590458882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false)}

def a8592031746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false)}

def a8598323202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false)}

def a9126805506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false)}

def a42949672962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,1),false)}

def a146028888066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,2),false)}

theorem r103 : RobS (insert first (PHP 5 4)) 3 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934594 a8589934602 (by decide +kernel) r43)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a8589934602 ((0,1),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a8589934594 a8589934626 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589934602 a8589934626 (by decide +kernel) (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a8589934594 a8589934722 ((0,3),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a8589934594 a8589935106 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8589936642 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8589942786 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942786 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8589967362 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967362 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8590065666 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8590458882 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8592031746 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8598323202 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8623489026 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a8589934594 a8724152322 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a8589934594 a9126805506 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805506 a11425415682 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a8589934594 a10737418242 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a42949672962 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672962) (by decide +kernel) (transport p5_40123 p4_0123 a522 a42949672962 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8589934594 a146028888066 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a146028888066) (by decide +kernel) (transport p5_40123 p4_0213 a522 a146028888066 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8589934594 a558345748482 ((4,3),false) (by decide +kernel) (by decide +kernel) r39)

def a8589934600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false)}

def a8589934632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,0),false)}

def a8589935112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,0),false)}

def a8589936648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,0),false)}

def a8590065672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false)}

def a8590458888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,0),false)}

def a8592031752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false)}

def a8598323208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false)}

def a42949672968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,1),false)}

def a146028888072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,2),false)}

theorem r104 : RobS (insert first (PHP 5 4)) 3 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934600 a8589934602 (by decide +kernel) r43)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934600 a8589934602 ((0,0),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a8589934632 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934600 a8589934728 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934600 a8589935112 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935112 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934600 a8589936648 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934600 a8589942792 ((1,2),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a8589934600 a8589967368 ((1,3),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a8589934600 a8590065672 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934600 a8590458888 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40213 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934600 a8592031752 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589942792 a8592031752 (by decide +kernel) (by decide +kernel) r73))
  · exact Or.inl (branch_weaken a8589934600 a8598323208 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589967368 a8598323208 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a8589934600 a8623489032 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a8589934600 a8724152328 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934600 a9126805512 ((3,2),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a8589934600 a10737418248 ((3,3),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a42949672968 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672968) (by decide +kernel) (transport p5_40123 p4_1023 a522 a42949672968 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8589934600 a146028888072 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a146028888072) (by decide +kernel) (transport p5_40123 p4_0213 a8202 a146028888072 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8589934600 a558345748488 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false)}

def a648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false)}

def a8328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false)}

def a131208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false)}

def a524424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false)}

def a2097288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false)}

def a8388744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false)}

def a33554568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false)}

def a536871048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false)}

def a34359738504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false)}

def a137438953608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,2),false)}

def a137977929882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r105 : RobS (insert first (PHP 5 4)) 3 (↑a136 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a136 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136 a137977929882 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a136 a136 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136 a8623620777 ((0,2),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a136 a136 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136 a648 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a648 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a136 a2184 ((1,1),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a136 a8328 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136 a32904 ((1,3),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a136 a131208 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a136 a524424 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2184 a524424 (by decide +kernel) (by decide +kernel) r67))
  · exact Or.inl (branch_weaken a136 a2097288 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_02134 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136 a8388744 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32904 a8388744 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a136 a33554568 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a136 a134217864 ((3,1),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a136 a536871048 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871048 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a136 a2147483784 ((3,3),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a136 a8589934728 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a136 a34359738504 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738504) (by decide +kernel) (transport p5_04123 p4_1302 a522 a34359738504 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a136 a137438953608 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137438953608) (by decide +kernel) (transport p5_04123 p4_1320 a8202 a137438953608 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a136 a549755814024 ((4,3),false) (by decide +kernel) (by decide +kernel) r40)

def a130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false)}

def a2178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false)}

def a8322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false)}

def a131202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false)}

def a524418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false)}

def a2097282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false)}

def a8388738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false)}

def a134217858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false)}

def a536871042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false)}

def a34359738498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false)}

def a34494482598 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a137438953602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,2),false)}

theorem r106 : RobS (insert first (PHP 5 4)) 3 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a130 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a130 a130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a137977929882 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a130 a34494482598 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a130 a130 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a642 ((1,0),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a130 a2178 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a8322 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8322 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a32898 ((1,3),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a130 a131202 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a642 a131202 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a130 a524418 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_02134 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a2097282 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_02134 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a8388738 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32898 a8388738 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a130 a33554562 ((3,0),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a130 a134217858 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a536871042 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a2147483778 ((3,3),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a130 a8589934722 ((4,0),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a130 a34359738498 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738498) (by decide +kernel) (transport p5_04123 p4_0312 a8202 a34359738498 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a130 a137438953602 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137438953602) (by decide +kernel) (transport p5_04123 p4_0321 a8202 a137438953602 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a130 a549755814018 ((4,3),false) (by decide +kernel) (by decide +kernel) r41)

def a40 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false)}

def a552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false)}

def a8232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false)}

def a32808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false)}

def a131112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false)}

def a524328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false)}

def a2097192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false)}

def a8388648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false)}

def a33554472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false)}

def a536870952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false)}

def a2147483688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false)}

def a34359738408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false)}

def a137438953512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,2),false)}

theorem r107 : RobS (insert first (PHP 5 4)) 3 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a40 a551911719018 (by decide +kernel) r86)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a40 a551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a40 a40 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a40 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a40 a552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a40 a2088 ((1,1),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a40 a8232 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a40 a32808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a40 a131112 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a40 a524328 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2088 a524328 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a40 a2097192 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a2088 a2097192 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a40 a8388648 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a40 a33554472 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a40 a134217768 ((3,1),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a40 a536870952 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217768 a536870952 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a40 a2147483688 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a40 a8589934632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a40 a34359738408 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738408) (by decide +kernel) (transport p5_04123 p4_1203 a522 a34359738408 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a40 a137438953512 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137438953512) (by decide +kernel) (transport p5_04123 p4_2103 a522 a137438953512 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a40 a549755813928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r86))

def a10 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false)}

def a32778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false)}

def a131082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false)}

def a524298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false)}

def a2097162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false)}

def a8388618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false)}

def a536870922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false)}

def a2147483658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false)}

def a34359738378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false)}

def a137438953482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,2),false)}

theorem r108 : RobS (insert first (PHP 5 4)) 3 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10 a551911719018 (by decide +kernel) r86)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10 a10 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a10 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a10 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a10 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a10 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a10 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a10 a131082 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a522 a131082 (by decide +kernel) (by decide +kernel) r74))
  · exact Or.inl (branch_weaken a10 a524298 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2058 a524298 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a10 a2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_02134 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a10 a33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a10 a134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a10 a536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10 a2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a10 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a10 a34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738378) (by decide +kernel) (transport p5_04123 p4_1023 a522 a34359738378 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a10 a137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137438953482) (by decide +kernel) (transport p5_04123 p4_0123 a8202 a137438953482 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a10 a549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r86))

def a524802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false)}

def a2147483776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false)}

def a2147483808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false)}

def a2147484288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,3),false)}

def a2147485824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,3),false)}

def a2147491968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,3),false)}

def a2147516544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,3),false)}

def a2147614848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,3),false)}

def a2148008064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false)}

def a2149580928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,3),false)}

def a2155872384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,3),false)}

def a2684354688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false)}

def a36507222144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,1),false)}

def a139586437248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,2),false)}

theorem r109 : RobS (insert first (PHP 5 4)) 3 (↑a2147483776 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483776 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483776 a2147483778 (by decide +kernel) r58)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483776 a2147483778 ((0,0),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a2147483776 a2147483784 ((0,1),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a2147483776 a2147483808 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2147483784 a2147483808 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a2147483776 a2147483776 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483776 a2147484288 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484288 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a2147483776 a2147485824 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485824 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a2147483776 a2147491968 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491968 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a2147483776 a2147516544 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516544 a551910277248 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719018 a551910277248 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a2147483776 a2147614848 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719018 a551910277248 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a2147483776 a2148008064 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719018 a551910277248 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a2147483776 a2149580928 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580928 a551910277248 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a551911719018 a551910277248 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a2147483776 a2155872384 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))
  · exact Or.inl (branch_weaken a2147483776 a2181038208 ((3,0),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a2147483776 a2281701504 ((3,1),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a2147483776 a2684354688 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2281701504 a2684354688 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a2147483776 a2147483776 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483776 a10737418368 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a36507222144 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507222144) (by decide +kernel) (transport p5_03412 p4_3102 a524802 a36507222144 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2147483776 a139586437248 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a139586437248) (by decide +kernel) (transport p5_03412 p4_3201 a524802 a139586437248 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2147483776 a551903297664 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r86)))

def a131586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false)}

def a134217736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false)}

def a134218248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false)}

def a134219784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false)}

def a134225928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false)}

def a134250504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false)}

def a134348808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false)}

def a134742024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false)}

def a136314888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false)}

def a142606344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false)}

def a34493956104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,1),false)}

def a34494522888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137573171208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,2),false)}

theorem r110 : RobS (insert first (PHP 5 4)) 3 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217736 a134217738 (by decide +kernel) r62)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217736 a134217738 ((0,0),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a134217768 ((0,2),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a134217736 a134217864 ((0,3),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a134217736 a134218248 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218248 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134219784 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134225928 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134250504 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250504 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134348808 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134742024 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a136314888 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a142606344 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a167772168 ((3,0),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a671088648 ((3,2),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a134217736 a2281701384 ((3,3),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a134217736 a8724152328 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a34493956104 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34493956104) (by decide +kernel) (transport p5_03412 p4_1023 a131586 a34493956104 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a134217736 a137573171208 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137573171208) (by decide +kernel) (transport p5_03412 p4_1203 a524802 a137573171208 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134217736 a549890031624 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a33554434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false)}

def a33554466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false)}

def a33554946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false)}

def a33556482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false)}

def a33562626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false)}

def a33587202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false)}

def a33685506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false)}

def a34078722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false)}

def a35651586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false)}

def a41943042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false)}

def a570425346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false)}

def a34393292802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,1),false)}

def a137472507906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,2),false)}

theorem r111 : RobS (insert first (PHP 5 4)) 3 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554434 a33554442 (by decide +kernel) r63)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554434 a33554434 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a33554442 ((0,1),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a33554434 a33554466 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a33554442 a33554466 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a33554434 a33554562 ((0,3),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a33554434 a33554946 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a33556482 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a33562626 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562626 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a33587202 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a33685506 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a34078722 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a35651586 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a41943042 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a33554434 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a167772162 ((3,1),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a33554434 a570425346 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a167772162 a570425346 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a33554434 a2181038082 ((3,3),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a33554434 a8623489026 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r87)))
  · exact Or.inl (branch_weaken a33554434 a34393292802 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393292802) (by decide +kernel) (transport p5_03412 p4_0123 a524802 a34393292802 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33554434 a137472507906 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 2 (↑a137472507906) (by decide +kernel) (transport p5_03412 p4_0213 a524802 a137472507906 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33554434 a549789368322 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r111

end RUPResearch.KernelDominance2
