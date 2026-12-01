import KernelDominance8Node12

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a33554434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false)}

def a33554466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false)}

def a33554946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false)}

def a33556482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false)}

def a33562626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false)}

def a33587202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false)}

def a35651586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false)}

def a570425346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false)}

def a34393292802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,1),false)}

theorem r208 : RobS (insert first (PHP 5 4)) 3 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554434 a33554442 (by decide +kernel) r102)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554434 a33554434 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a33554442 ((0,1),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a33554434 a33554466 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8589934602 a33554466 (by decide +kernel) (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a33554434 a33554562 ((0,3),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a33554434 a33554946 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a33554434 a33556482 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33554434 a33562626 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562626 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33554434 a33587202 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33554434 a33685506 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33554434 a34078722 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a33554434 a35651586 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a33554434 a41943042 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a33554434 a33554434 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a167772162 ((3,1),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a33554434 a570425346 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a570425346) (by decide +kernel) (transport p5_30124 p4_0213 a522 a570425346 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a33554434 a2181038082 ((3,3),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a33554434 a8623489026 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33554434 a34393292802 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393292802) (by decide +kernel) (transport p5_03412 p4_0123 a524802 a34393292802 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33554434 a137472507906 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554434 a549789368322 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8589934600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false)}

def a8589935112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,0),false)}

def a8589936648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,0),false)}

def a8589942792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false)}

def a8590065672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false)}

def a9126805512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false)}

def a42949672968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,1),false)}

theorem r209 : RobS (insert first (PHP 5 4)) 3 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934600 a8589934602 (by decide +kernel) r103)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934600 a8589934602 ((0,0),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a8589934632 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8589934600 a8589934728 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8589934600 a8589935112 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935112 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8589934600 a8589936648 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a8589934600 a8589942792 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a33562632 a8589942792 (by decide +kernel) (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a8589934600 a8589967368 ((1,3),false) (by decide +kernel) (by decide +kernel) r147)
  · exact Or.inl (branch_weaken a8589934600 a8590065672 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8589934600 a8590458888 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a8589934600 a8592031752 ((2,2),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a8589934600 a8598323208 ((2,3),false) (by decide +kernel) (by decide +kernel) r140)
  · exact Or.inl (branch_weaken a8589934600 a8623489032 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8589934600 a8724152328 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a8589934600 a9126805512 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a9126805512) (by decide +kernel) (transport p5_40312 p4_0123 a2099202 a9126805512 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8589934600 a10737418248 ((3,3),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a42949672968 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672968) (by decide +kernel) (transport p5_40123 p4_1023 a522 a42949672968 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8589934600 a146028888072 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a8589934600 a558345748488 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

def a524296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false)}

def a524808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false)}

def a526344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false)}

def a532488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false)}

def a557064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false)}

def a537395208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false)}

def a34360262664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,1),false)}

theorem r210 : RobS (insert first (PHP 5 4)) 3 (↑a524296 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524296 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524296 a524298 (by decide +kernel) r120)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524296 a524298 ((0,0),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a524296 a524296 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524296 a524328 ((0,2),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a524296 a524424 ((0,3),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a524296 a524808 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524808 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a526344 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a524296 a532488 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a557064 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557064 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a655368 ((2,0),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a524296 a524296 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524296 a2621448 ((2,2),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a524296 a8912904 ((2,3),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a524296 a34078728 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a134742024 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a537395208 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537395208) (by decide +kernel) (transport p5_02314 p4_1203 a524802 a537395208 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a524296 a2148007944 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a8590458888 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a524296 a34360262664 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262664) (by decide +kernel) (transport p5_02413 p4_1023 a131586 a34360262664 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a524296 a137439477768 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a524296 a549756338184 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

def a2097160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false)}

def a2097672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false)}

def a2099208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false)}

def a2105352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false)}

def a2228232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false)}

def a10485768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false)}

def a538968072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false)}

def a34361835528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false)}

theorem r211 : RobS (insert first (PHP 5 4)) 3 (↑a2097160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097160 a2097162 (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097160 a2097162 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2097160 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097160 a2097192 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524328 a2097192 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a2097160 a2097288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2097672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2099202 a2097672 (by decide +kernel) (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a2097160 a2099208 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2105352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2129928 ((1,3),false) (by decide +kernel) (by decide +kernel) r160)
  · exact Or.inl (branch_weaken a2097160 a2228232 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2621448 ((2,1),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a2097160 a2097160 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097160 a10485768 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485768 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a35651592 ((3,0),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a2097160 a136314888 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a538968072 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a538968072) (by decide +kernel) (transport p5_23014 p4_2103 a524802 a538968072 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2097160 a2149580808 ((3,3),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a2097160 a8592031752 ((4,0),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a2097160 a34361835528 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34361835528) (by decide +kernel) (transport p5_04213 p4_1203 a524802 a34361835528 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2097160 a137441050632 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a549757911048 ((4,3),false) (by decide +kernel) (by decide +kernel) r121)

def a8388616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false)}

def a8389128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false)}

def a8390664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false)}

def a8421384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false)}

def a545259528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false)}

def a34368126984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,1),false)}

theorem r212 : RobS (insert first (PHP 5 4)) 3 (↑a8388616 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388616 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388616 a8388618 (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388616 a8388618 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a8388616 a8388616 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388616 a8388648 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a8388616 a8388744 ((0,3),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a8388616 a8389128 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8390658 a8389128 (by decide +kernel) (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a8388616 a8390664 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390664 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388616 a8396808 ((1,2),false) (by decide +kernel) (by decide +kernel) r158)
  · exact Or.inl (branch_weaken a8388616 a8421384 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421384 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a8388616 a8519688 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388616 a8912904 ((2,1),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a8388616 a10485768 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485768 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388616 a8388616 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388616 a41943048 ((3,0),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a8388616 a142606344 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388616 a545259528 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a545259528) (by decide +kernel) (transport p5_03214 p4_1230 a2099202 a545259528 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8388616 a2155872264 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a8388616 a8598323208 ((4,0),false) (by decide +kernel) (by decide +kernel) r140)
  · exact Or.inl (branch_weaken a8388616 a34368126984 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368126984) (by decide +kernel) (transport p5_04213 p4_1302 a524802 a34368126984 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8388616 a137447342088 ((4,2),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a8388616 a549764202504 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r167))

def a131080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false)}

def a131592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false)}

def a133128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false)}

def a537001992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false)}

def a34359869448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false)}

theorem r213 : RobS (insert first (PHP 5 4)) 3 (↑a131080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131080 a131082 (by decide +kernel) r129)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131080 a131082 ((0,0),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a131080 a131080 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131080 a131112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131080 a131208 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131080 a131592 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131592 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131080 a133128 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a139272 ((1,2),false) (by decide +kernel) (by decide +kernel) r159)
  · exact Or.inl (branch_weaken a131080 a163848 ((1,3),false) (by decide +kernel) (by decide +kernel) r162)
  · exact Or.inl (branch_weaken a131080 a131080 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131080 a655368 ((2,1),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a131080 a2228232 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a8519688 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a33685512 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131080 a134348808 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a537001992 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537001992) (by decide +kernel) (transport p5_20314 p4_0123 a2099202 a537001992 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a131080 a2147614728 ((3,3),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a131080 a8590065672 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131080 a34359869448 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869448) (by decide +kernel) (transport p5_04213 p4_1023 a524802 a34359869448 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a131080 a137439084552 ((4,2),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a131080 a549755944968 ((4,3),false) (by decide +kernel) (by decide +kernel) r139)

def a524416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false)}

def a524448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false)}

def a524928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false)}

def a526464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false)}

def a532608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false)}

def a557184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false)}

def a537395328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false)}

def a34360262784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,1),false)}

theorem r214 : RobS (insert first (PHP 5 4)) 3 (↑a524416 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524416 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524416 a524418 (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524416 a524418 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a524424 ((0,1),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a524416 a524448 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a524448 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a524416 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524416 a524928 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a557058 a524928 (by decide +kernel) (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a524416 a526464 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526464 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a532608 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2129928 a532608 (by decide +kernel) (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a524416 a557184 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557184 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a655488 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a524416 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524416 a2621568 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a8913024 ((2,3),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a524416 a34078848 ((3,0),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a524416 a134742144 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a537395328 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537395328) (by decide +kernel) (transport p5_23014 p4_1230 a2099202 a537395328 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a524416 a2148008064 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a8590459008 ((4,0),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a524416 a34360262784 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262784) (by decide +kernel) (transport p5_24013 p4_1302 a524802 a34360262784 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a524416 a137439477888 ((4,2),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a524416 a549756338304 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a524290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false)}

def a524322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false)}

def a526338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false)}

def a532482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false)}

def a537395202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false)}

def a34360262658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false)}

theorem r215 : RobS (insert first (PHP 5 4)) 3 (↑a524290 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524290 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524290 a524298 (by decide +kernel) r120)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524290 a524290 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524290 a524298 ((0,1),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a524290 a524322 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a524418 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a524802 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a524290 a526338 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a532482 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2099202 a532482 (by decide +kernel) (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524290 a557058 ((1,3),false) (by decide +kernel) (by decide +kernel) r164)
  · exact Or.inl (branch_weaken a524290 a655362 ((2,0),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a524290 a524290 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524290 a2621442 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a524290 a8912898 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a524290 a34078722 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a524290 a134742018 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a537395202 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537395202) (by decide +kernel) (transport p5_02314 p4_0123 a2099202 a537395202 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a524290 a2148007938 ((3,3),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a524290 a8590458882 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a524290 a34360262658 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262658) (by decide +kernel) (transport p5_24013 p4_1023 a524802 a34360262658 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a524290 a137439477762 ((4,2),false) (by decide +kernel) (by decide +kernel) r135)
  · exact Or.inl (branch_weaken a524290 a549756338178 ((4,3),false) (by decide +kernel) (by decide +kernel) r141)

def a8388736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false)}

def a8388768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false)}

def a8389248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,3),false)}

def a8390784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,3),false)}

def a8396928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,3),false)}

def a8421504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false)}

def a10485888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false)}

def a545259648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false)}

def a8598323328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,0),false)}

def a34368127104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,1),false)}

def a137447342208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,2),false)}

def a549764202624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,3),false)}

theorem r216 : RobS (insert first (PHP 5 4)) 3 (↑a8388736 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388736 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388736 a8388738 (by decide +kernel) r130)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388736 a8388738 ((0,0),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a8388736 a8388744 ((0,1),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a8388736 a8388768 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8388744 a8388768 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a8388736 a8388736 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388736 a8389248 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389248 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a8388736 a8390784 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390784 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a8388736 a8396928 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396928 a551911713408 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a8388736 a8421504 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421504 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a8519808 ((2,0),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a8388736 a8913024 ((2,1),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a8388736 a10485888 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8913024 a10485888 (by decide +kernel) (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a8388736 a8388736 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388736 a41943168 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a142606464 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a545259648 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a545259648) (by decide +kernel) (transport p5_02314 p4_3201 a524802 a545259648 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8388736 a2155872384 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a8388736 a8598323328 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a34368127104 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368127104) (by decide +kernel) (transport p5_02413 p4_3102 a524802 a34368127104 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8388736 a137447342208 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342208 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a549764202624 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))

def a131074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false)}

def a131106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false)}

def a133122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false)}

def a139266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false)}

def a163842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false)}

def a2228226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false)}

def a537001986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,2),false)}

def a8590065666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false)}

def a34359869442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,1),false)}

def a137439084546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,2),false)}

def a549755944962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,3),false)}

theorem r217 : RobS (insert first (PHP 5 4)) 3 (↑a131074 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131074 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131074 a131082 (by decide +kernel) r129)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131074 a131074 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131074 a131082 ((0,1),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a131074 a131106 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a131082 a131106 (by decide +kernel) (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a131074 a131202 ((0,3),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a131074 a131586 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a133122 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a131074 a139266 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139266 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a131074 a163842 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163842 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a131074 a131074 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131074 a655362 ((2,1),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a131074 a2228226 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a655362 a2228226 (by decide +kernel) (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a131074 a8519682 ((2,3),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a131074 a33685506 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a131074 a134348802 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a537001986 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537001986) (by decide +kernel) (transport p5_02314 p4_0213 a524802 a537001986 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a131074 a2147614722 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a8590065666 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a131074 a34359869442 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869442) (by decide +kernel) (transport p5_02413 p4_0123 a524802 a34359869442 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a131074 a137439084546 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a549755944962 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a131200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false)}

def a131232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false)}

def a131712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false)}

def a133248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false)}

def a139392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false)}

def a163968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false)}

def a2228352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false)}

def a537002112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false)}

def a8590065792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false)}

def a34359869568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,1),false)}

def a137439084672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,2),false)}

def a549755945088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,3),false)}

theorem r218 : RobS (insert first (PHP 5 4)) 3 (↑a131200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131200 a131202 (by decide +kernel) r131)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131200 a131202 ((0,0),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a131200 a131208 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131200 a131232 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a131232 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131200 a131200 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131200 a131712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131712 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131200 a133248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a163848 a133248 (by decide +kernel) (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a131200 a139392 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a163848 a139392 (by decide +kernel) (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a131200 a163968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163968 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a131200 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131200 a655488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a2228352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228352 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a8519808 ((2,3),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a131200 a33685632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131200 a134348928 ((3,1),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a131200 a537002112 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537002112) (by decide +kernel) (transport p5_23014 p4_0231 a2099202 a537002112 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a131200 a2147614848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a8590065792 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a131200 a34359869568 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869568) (by decide +kernel) (transport p5_24013 p4_0132 a2099202 a34359869568 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a131200 a137439084672 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134348928 a137439084672 (by decide +kernel) (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a131200 a549755945088 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8388610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false)}

def a8388642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false)}

def a8389122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false)}

def a8396802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false)}

def a8421378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false)}

def a10485762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false)}

def a545259522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false)}

def a8598323202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false)}

def a34368126978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,1),false)}

def a137447342082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,2),false)}

def a549764202498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,3),false)}

theorem r219 : RobS (insert first (PHP 5 4)) 3 (↑a8388610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388610 a8388618 (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388610 a8388610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388610 a8388618 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a8388610 a8388642 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a8388610 a8388738 ((0,3),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a8388610 a8389122 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389122 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8388610 a8390658 ((1,1),false) (by decide +kernel) (by decide +kernel) r163)
  · exact Or.inl (branch_weaken a8388610 a8396802 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8390658 a8396802 (by decide +kernel) (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a8388610 a8421378 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421378 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a8388610 a8519682 ((2,0),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a8388610 a8912898 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8388610 a10485762 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8388610 a8388610 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388610 a41943042 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8388610 a142606338 ((3,1),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a8388610 a545259522 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a545259522) (by decide +kernel) (transport p5_03214 p4_0231 a2099202 a545259522 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8388610 a2155872258 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a8388610 a8598323202 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8388610 a34368126978 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368126978) (by decide +kernel) (transport p5_04213 p4_0132 a2099202 a34368126978 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8388610 a137447342082 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a142606338 a137447342082 (by decide +kernel) (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8388610 a549764202498 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r167))

def a32896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false)}

def a32928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false)}

def a33408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false)}

def a34944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false)}

def a41088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false)}

def a2130048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false)}

def a536903808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,2),false)}

def a8589967488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,0),false)}

def a34359771264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,1),false)}

def a137438986368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,2),false)}

def a549755846784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,3),false)}

theorem r220 : RobS (insert first (PHP 5 4)) 3 (↑a32896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32896 a32898 (by decide +kernel) r144)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32896 a32898 ((0,0),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a32896 a32904 ((0,1),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a32896 a32928 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a32904 a32928 (by decide +kernel) (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32896 a32896 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32896 a33408 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32898 a33408 (by decide +kernel) (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a32896 a34944 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32904 a34944 (by decide +kernel) (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32896 a41088 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a32904 a41088 (by decide +kernel) (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a32896 a32896 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32896 a163968 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163968 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a557184 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557184 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a2130048 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130048 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a8421504 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421504 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a33587328 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587328 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a134250624 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250624 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a536903808 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536903808) (by decide +kernel) (transport p5_01324 p4_3201 a524802 a536903808 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a32896 a2147516544 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516544 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a8589967488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a34359771264 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359771264) (by decide +kernel) (transport p5_01423 p4_3102 a524802 a34359771264 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a32896 a137438986368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a549755846784 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846784 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a32776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false)}

def a33288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false)}

def a34824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false)}

def a40968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false)}

def a536903688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false)}

def a34359771144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,1),false)}

theorem r221 : RobS (insert first (PHP 5 4)) 3 (↑a32776 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32776 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32776 a32778 (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32776 a32778 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a32776 a32776 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32776 a32808 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a32776 a32904 ((0,3),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a32776 a33288 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33288 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32776 a34824 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2184 a34824 (by decide +kernel) (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a32776 a40968 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a40968 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32776 a32776 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32776 a163848 ((2,0),false) (by decide +kernel) (by decide +kernel) r162)
  · exact Or.inl (branch_weaken a32776 a557064 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557064 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32776 a2129928 ((2,2),false) (by decide +kernel) (by decide +kernel) r160)
  · exact Or.inl (branch_weaken a32776 a8421384 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421384 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a32776 a33587208 ((3,0),false) (by decide +kernel) (by decide +kernel) r142)
  · exact Or.inl (branch_weaken a32776 a134250504 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250504 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32776 a536903688 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536903688) (by decide +kernel) (transport p5_03124 p4_1230 a2099202 a536903688 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a32776 a2147516424 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516424 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a32776 a8589967368 ((4,0),false) (by decide +kernel) (by decide +kernel) r147)
  · exact Or.inl (branch_weaken a32776 a34359771144 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359771144) (by decide +kernel) (transport p5_04123 p4_1302 a524802 a34359771144 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a32776 a137438986248 ((4,2),false) (by decide +kernel) (by decide +kernel) r145)
  · exact Or.inl (branch_weaken a32776 a549755846664 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846664 a551911719018 (by decide +kernel) r167))

def a32770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false)}

def a32802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false)}

def a33282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false)}

def a34818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false)}

def a40962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false)}

def a2129922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false)}

def a536903682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false)}

def a8589967362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false)}

def a34359771138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,1),false)}

def a137438986242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,2),false)}

def a549755846658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,3),false)}

theorem r222 : RobS (insert first (PHP 5 4)) 3 (↑a32770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32770 a32778 (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32770 a32770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32770 a32778 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a32770 a32802 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a32770 a32898 ((0,3),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a32770 a33282 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a642 a33282 (by decide +kernel) (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a32770 a34818 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a32770 a40962 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a40962 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a32770 a32770 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32770 a163842 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163842 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a32770 a557058 ((2,1),false) (by decide +kernel) (by decide +kernel) r164)
  · exact Or.inl (branch_weaken a32770 a2129922 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a557058 a2129922 (by decide +kernel) (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a32770 a8421378 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421378 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a32770 a33587202 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a32770 a134250498 ((3,1),false) (by decide +kernel) (by decide +kernel) r146)
  · exact Or.inl (branch_weaken a32770 a536903682 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536903682) (by decide +kernel) (transport p5_03124 p4_0231 a2099202 a536903682 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a32770 a2147516418 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516418 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a32770 a8589967362 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967362 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a32770 a34359771138 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359771138) (by decide +kernel) (transport p5_04123 p4_0132 a2099202 a34359771138 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a32770 a137438986242 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134250498 a137438986242 (by decide +kernel) (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a32770 a549755846658 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846658 a551911719018 (by decide +kernel) r167))

def a2056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false)}

def a2568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false)}

def a10248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false)}

def a536872968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false)}

def a34359740424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,1),false)}

theorem r223 : RobS (insert first (PHP 5 4)) 3 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2056 a2058 (by decide +kernel) r150)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2056 a2058 ((0,0),false) (by decide +kernel) (by decide +kernel) r150)
  · exact Or.inl (branch_weaken a2056 a2056 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a2088 ((0,2),false) (by decide +kernel) (by decide +kernel) r149)
  · exact Or.inl (branch_weaken a2056 a2184 ((0,3),false) (by decide +kernel) (by decide +kernel) r148)
  · exact Or.inl (branch_weaken a2056 a2568 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2058 a2568 (by decide +kernel) (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a2056 a2056 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a10248 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a2056 a34824 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2184 a34824 (by decide +kernel) (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2056 a133128 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a526344 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a2056 a2099208 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a8390664 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390664 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a33556488 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a134219784 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a536872968 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536872968) (by decide +kernel) (transport p5_01324 p4_1203 a524802 a536872968 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2056 a2147485704 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485704 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a8589936648 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a2056 a34359740424 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359740424) (by decide +kernel) (transport p5_01423 p4_1023 a131586 a34359740424 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a2056 a137438955528 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a2056 a549755815944 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

#print axioms r223

end RUPResearch.KernelDominance8
