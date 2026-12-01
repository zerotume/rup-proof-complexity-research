import KernelDominance5Node2

namespace RUPResearch.KernelDominance5

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a536870920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false)}

def a536870922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false)}

def a536870952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false)}

def a536871048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false)}

def a536871432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false)}

def a536872968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false)}

def a536879112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false)}

def a536903688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false)}

def a537001992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false)}

def a537395208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false)}

def a538968072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false)}

def a545259528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false)}

def a570425352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false)}

def a2684354568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false)}

def a9126805512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false)}

def a34896609288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,1),false)}

def a137975824392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,2),false)}

def a137977929882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r48 : RobS (insert first (PHP 5 4)) 3 (↑a536870920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536870920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870920 a536870922 (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870920 a536870922 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a536870920 a536870920 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870920 a536870952 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217768 a536870952 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a536870920 a536871048 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871048 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a536870920 a536871432 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536872962 a536871432 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a536870920 a536872968 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872968 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a536879112 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879112 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a536870920 a536903688 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2147491848 a536903688 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a536870920 a537001992 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a536872962 a537001992 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a536870920 a537395208 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395208 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30214 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a538968072 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968072 a137977929882 (by decide +kernel) (learned_transport p5_02134 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a536870920 a545259528 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a2147491848 a545259528 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a536870920 a570425352 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425352 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a671088648 ((3,1),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a536870920 a536870920 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870920 a2684354568 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354568 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a9126805512 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a137472507912 a9126805512 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a536870920 a34896609288 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609288 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a137975824392 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824392 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a536870920 a550292684808 ((4,3),false) (by decide +kernel) (by decide +kernel) r23)

def a33554440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false)}

def a33554472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false)}

def a33554568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false)}

def a33554952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false)}

def a33556488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false)}

def a33587208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false)}

def a33685512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false)}

def a34078728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false)}

def a35651592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false)}

def a41943048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false)}

def a2181038088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false)}

def a549789368328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,3),false)}

theorem r49 : RobS (insert first (PHP 5 4)) 3 (↑a33554440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554440 a33554442 (by decide +kernel) r29)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554440 a33554442 ((0,0),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a33554440 a33554440 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554440 a33554472 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a33554440 a33554568 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a33554440 a33554952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554952 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a33554440 a33556488 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a33562632 ((1,2),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a33554440 a33587208 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a33562632 a33587208 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a33554440 a33685512 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a33554440 a34078728 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30214 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a35651592 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a33562632 a35651592 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a33554440 a41943048 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a33562632 a41943048 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a33554440 a33554440 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554440 a167772168 ((3,1),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a33554440 a570425352 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425352 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a2181038088 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a8623489032 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a33554440 a34393292808 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292808 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a137472507912 ((4,2),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a33554440 a549789368328 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137472507912 a549789368328 (by decide +kernel) (by decide +kernel) r24))

def a33554434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false)}

def a33554466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false)}

def a33554562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false)}

def a33554946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false)}

def a33556482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false)}

def a33562626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false)}

def a33587202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false)}

def a33685506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false)}

def a34078722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false)}

def a35651586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false)}

def a41943042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false)}

def a570425346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false)}

def a2181038082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false)}

def a137472507906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,2),false)}

def a549789368322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,3),false)}

theorem r50 : RobS (insert first (PHP 5 4)) 3 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554434 a33554442 (by decide +kernel) r29)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554434 a33554434 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a33554442 ((0,1),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a33554434 a33554466 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a33554442 a33554466 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a33554434 a33554562 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a33554442 a33554562 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a33554434 a33554946 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a33556482 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a33562626 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562626 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a33587202 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0312 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a33685506 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a34078722 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a35651586 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a41943042 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0312 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a33554434 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a167772162 ((3,1),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a33554434 a570425346 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a167772162 a570425346 (by decide +kernel) (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a33554434 a2181038082 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a167772162 a2181038082 (by decide +kernel) (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a33554434 a8623489026 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a33554434 a34393292802 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0123 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a33554434 a137472507906 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a33554434 a549789368322 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0312 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))

def a134217730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false)}

def a134217762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false)}

def a134217858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false)}

def a134218242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false)}

def a134219778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false)}

def a134225922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false)}

def a134250498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false)}

def a134348802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false)}

def a134742018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false)}

def a136314882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false)}

def a142606338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false)}

def a2281701378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false)}

def a8724152322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false)}

def a549890031618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,3),false)}

theorem r51 : RobS (insert first (PHP 5 4)) 3 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217730 a134217738 (by decide +kernel) r28)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217730 a134217730 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a134217738 ((0,1),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a134217730 a134217762 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217730 a134217858 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0321 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217730 a134218242 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a134217730 a134219778 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217730 a134225922 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a536872962 a134225922 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a134217730 a134250498 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a536872962 a134250498 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a134217730 a134348802 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a134217730 a134742018 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (learned_transport p5_02134 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217730 a136314882 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a536872962 a136314882 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a134217730 a142606338 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0312 first a536872962 a142606338 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a134217730 a167772162 ((3,0),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a134217730 a134217730 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a671088642 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a134217730 a2281701378 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a134217730 a8724152322 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a134217730 a34493956098 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217730 a137573171202 ((4,2),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a134217730 a549890031618 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137573171202 a549890031618 (by decide +kernel) (by decide +kernel) r26))

def a40 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false)}

def a552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false)}

def a8232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false)}

def a32808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false)}

def a131112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false)}

def a524328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false)}

def a2097192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false)}

def a8388648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false)}

def a2147483688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false)}

def a8589934632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,0),false)}

def a34359738408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false)}

def a137438953512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,2),false)}

def a549755813928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,3),false)}

theorem r52 : RobS (insert first (PHP 5 4)) 3 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a40 a551911719018 (by decide +kernel) r37)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a40 a551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a40 a40 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a40 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a40 a552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a40 a2088 ((1,1),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a40 a8232 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a40 a32808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a40 a131112 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a40 a524328 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2088 a524328 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a40 a2097192 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a2088 a2097192 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a40 a8388648 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a40 a33554472 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a40 a134217768 ((3,1),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a40 a536870952 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217768 a536870952 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a40 a2147483688 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a40 a8589934632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a40 a34359738408 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a134217768 a34359738408 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a40 a137438953512 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217768 a137438953512 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a40 a549755813928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r37))

def a10 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false)}

def a8202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false)}

def a32778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false)}

def a131082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false)}

def a524298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false)}

def a2097162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false)}

def a8388618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false)}

def a2147483658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false)}

def a8589934602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false)}

def a34359738378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false)}

def a137438953482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,2),false)}

def a549755813898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,3),false)}

theorem r53 : RobS (insert first (PHP 5 4)) 3 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10 a551911719018 (by decide +kernel) r37)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10 a10 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a10 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a10 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a10 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a10 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a10 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a10 a32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a10 a131082 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a522 a131082 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a10 a524298 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2058 a524298 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a10 a2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) (learned_transport p5_02134 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a10 a8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a10 a33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a10 a134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a10 a536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a10 a2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a10 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a33554442 a8589934602 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a10 a34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a134217738 a34359738378 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a10 a137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) (learned_transport p5_01243 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a10 a549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r37))

def a2056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false)}

def a2184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false)}

def a2568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false)}

def a10248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false)}

def a34824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false)}

def a133128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false)}

def a526344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false)}

def a2099208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false)}

def a8390664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false)}

def a2147485704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false)}

def a8589936648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,0),false)}

def a34359740424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,1),false)}

def a137438955528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,2),false)}

def a549755815944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,3),false)}

theorem r54 : RobS (insert first (PHP 5 4)) 3 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2056 a2058 (by decide +kernel) r34)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2056 a2058 ((0,0),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a2056 a2056 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a2088 ((0,2),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a2056 a2184 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2088 a2184 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a2056 a2568 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2058 a2568 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a2056 a2056 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a10248 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a2056 a34824 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0132 first a2088 a34824 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a2056 a133128 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2056 a526344 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a2099208 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2056 a8390664 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390664 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0321 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2056 a33556488 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a134219784 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2056 a536872968 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872968 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a2147485704 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485704 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a8589936648 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a34359740424 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740424 a34504837128 (by decide +kernel) (learned_transport p5_20143 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2056 a137438955528 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a549755815944 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0321 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false)}

def a546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false)}

def a642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false)}

def a2562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false)}

def a8706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false)}

def a33282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false)}

def a131586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false)}

def a524802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false)}

def a2097666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false)}

def a8389122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false)}

def a536871426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false)}

def a2147484162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false)}

def a8589935106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false)}

def a34359738882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,1),false)}

def a137438953986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,2),false)}

def a549755814402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,3),false)}

theorem r55 : RobS (insert first (PHP 5 4)) 3 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a514 a522 (by decide +kernel) r35)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a514 a514 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a522 ((0,1),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a514 a546 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a522 a546 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a514 a642 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a522 a642 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a514 a514 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a2562 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a514 a8706 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a522 a8706 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a514 a33282 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a522 a33282 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a514 a131586 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a514 a524802 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a514 a2097666 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097666 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a514 a8389122 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389122 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0312 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a514 a33554946 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a514 a134218242 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a514 a536871426 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871426 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a514 a2147484162 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484162 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a514 a8589935106 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) (learned_transport p5_20143 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a514 a34359738882 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738882 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0123 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a514 a137438953986 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953986 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a514 a549755814402 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0312 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))

def a8200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false)}

def a8328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false)}

def a8712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false)}

def a40968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false)}

def a139272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false)}

def a532488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false)}

def a2105352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false)}

def a8589942792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false)}

def a34359746568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false)}

def a137438961672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false)}

def a549755822088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,3),false)}

theorem r56 : RobS (insert first (PHP 5 4)) 3 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8200 a8202 (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8200 a8202 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a8200 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a8232 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a8200 a8328 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a8712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8712 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a10248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a8200 a8200 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a40968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40968 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a139272 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2099202 a139272 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a8200 a532488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a2105352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a8396808 ((2,3),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a8200 a33562632 ((3,0),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a8200 a134225928 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a536879112 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879112 a137977929882 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a2147491848 ((3,3),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a8200 a8589942792 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a33562632 a8589942792 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a8200 a34359746568 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746568 a34494522888 (by decide +kernel) (learned_transport p5_10243 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a137438961672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) (learned_transport p5_01243 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a8200 a549755822088 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a2147491848 a549755822088 (by decide +kernel) (by decide +kernel) r30))

def a2050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false)}

def a2082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false)}

def a2178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false)}

def a10242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false)}

def a34818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false)}

def a133122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false)}

def a526338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false)}

def a8390658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false)}

def a2147485698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false)}

def a8589936642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false)}

def a34359740418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false)}

def a137438955522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false)}

def a549755815938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,3),false)}

theorem r57 : RobS (insert first (PHP 5 4)) 3 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2050 a2058 (by decide +kernel) r34)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2050 a2050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a2058 ((0,1),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a2050 a2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2082 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2050 a2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0321 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2050 a2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a2050 a2050 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a10242 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10242 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a2050 a34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a2050 a133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a2050 a526338 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2050 a2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a2050 a8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2099202 a8390658 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a2050 a33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a2050 a134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2050 a536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a2050 a2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a536872962 a2147485698 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a2050 a8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a2050 a34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740418 a34494482598 (by decide +kernel) (learned_transport p5_01243 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a2050 a137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a536872962 a137438955522 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a2050 a549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0132 first a536872962 a549755815938 (by decide +kernel) (by decide +kernel) r32))

def a134217728 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false)}

def a134217760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false)}

def a134217856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false)}

def a134218240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false)}

def a134219776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false)}

def a134225920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false)}

def a134250496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false)}

def a134348800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false)}

def a134742016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false)}

def a136314880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false)}

def a142606336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false)}

def a2281701376 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false)}

def a8724152320 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false)}

def a549890031616 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,3),false)}

theorem r58 : RobS (insert first (PHP 5 4)) 4 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217728 a134217730 (by decide +kernel) r51)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217728 a134217730 ((0,0),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a134217728 a134217736 ((0,1),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a134217728 a134217760 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a536870920 a134217760 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217728 a134217856 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a536870920 a134217856 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217728 a134218240 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217730 a134218240 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a134217728 a134219776 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217736 a134219776 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a134217728 a134225920 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a536870920 a134225920 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217728 a134250496 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a536870920 a134250496 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217728 a134348800 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a134217730 a134348800 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a134217728 a134742016 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a134217736 a134742016 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a134217728 a136314880 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a536870920 a136314880 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217728 a142606336 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a536870920 a142606336 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217728 a167772160 ((3,0),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a134217728 a134217728 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217728 a671088640 ((3,2),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a134217728 a2281701376 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a671088640 a2281701376 (by decide +kernel) (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a134217728 a8724152320 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a34393292800 a8724152320 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a134217728 a34493956096 ((4,1),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a134217728 a137573171200 ((4,2),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a134217728 a549890031616 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137573171200 a549890031616 (by decide +kernel) (by decide +kernel) r44))

def a33554432 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false)}

def a33554464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false)}

def a33554560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false)}

def a33554944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false)}

def a33556480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false)}

def a33562624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false)}

def a33587200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false)}

def a33685504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false)}

def a34078720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false)}

def a35651584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false)}

def a41943040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false)}

def a570425344 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false)}

def a2181038080 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false)}

def a137472507904 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,2),false)}

def a549789368320 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,3),false)}

theorem r59 : RobS (insert first (PHP 5 4)) 4 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554432 a33554434 (by decide +kernel) r50)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554432 a33554434 ((0,0),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a33554432 a33554440 ((0,1),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a33554432 a33554464 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a33554440 a33554464 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a33554560 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a33554440 a33554560 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a33554944 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554434 a33554944 (by decide +kernel) (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a33554432 a33556480 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554440 a33556480 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a33562624 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a33554440 a33562624 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a33587200 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a33554440 a33587200 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a33685504 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a33554434 a33685504 (by decide +kernel) (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a33554432 a34078720 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a33554440 a34078720 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a35651584 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a33554440 a35651584 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a41943040 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a33554440 a41943040 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a33554432 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554432 a167772160 ((3,1),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a33554432 a570425344 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a167772160 a570425344 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a33554432 a2181038080 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a167772160 a2181038080 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a33554432 a8623489024 ((4,0),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a33554432 a34393292800 ((4,1),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a33554432 a137472507904 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34393292800 a137472507904 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a33554432 a549789368320 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a34393292800 a549789368320 (by decide +kernel) (by decide +kernel) r45))

def a8 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false)}

def a136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false)}

def a520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false)}

def a32776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false)}

def a131080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false)}

def a524296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false)}

def a2097160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false)}

def a8388616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false)}

def a2147483656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false)}

def a8589934600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false)}

def a34359738376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false)}

def a137438953480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false)}

def a549755813896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,3),false)}

theorem r60 : RobS (insert first (PHP 5 4)) 4 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8 a10 (by decide +kernel) r53)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8 a10 ((0,0),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a8 a8 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8 a40 ((0,2),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a8 a136 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a40 a136 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8 a520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2050 a520 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a8 a2056 ((1,1),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a8 a8200 ((1,2),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a8 a32776 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8200 a32776 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a8 a131080 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2050 a131080 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a8 a524296 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2056 a524296 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a8 a2097160 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8200 a2097160 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a8 a8388616 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a8200 a8388616 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a8 a33554440 ((3,0),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a8 a134217736 ((3,1),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a8 a536870920 ((3,2),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a8 a2147483656 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a536870920 a2147483656 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a8 a8589934600 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a33554440 a8589934600 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8 a34359738376 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a134217736 a34359738376 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a8 a137438953480 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a536870920 a137438953480 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a8 a549755813896 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0132 first a536870920 a549755813896 (by decide +kernel) (by decide +kernel) r48))

def a2 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false)}

def a34 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false)}

def a130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false)}

def a8194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false)}

def a32770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false)}

def a131074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false)}

def a524290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false)}

def a2097154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false)}

def a8388610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false)}

def a536870914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false)}

def a2147483650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false)}

def a8589934594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false)}

def a34359738370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false)}

def a137438953474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false)}

def a549755813890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,3),false)}

theorem r61 : RobS (insert first (PHP 5 4)) 4 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2 a10 (by decide +kernel) r53)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2 a2 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a2 a34 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a10 a34 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a2 a130 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a10 a130 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a2 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a2 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a2 a8194 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2050 a8194 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a2 a32770 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a2050 a32770 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a2 a131074 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a514 a131074 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a2 a524290 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2050 a524290 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a2 a2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a2050 a2097154 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a2 a8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0312 first a2050 a8388610 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a2 a33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a2 a134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a2 a536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217730 a536870914 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2 a2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a134217730 a2147483650 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a33554434 a8589934594 (by decide +kernel) (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a2 a34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a134217730 a34359738370 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2 a137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217730 a137438953474 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2 a549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0312 first a134217730 a549755813890 (by decide +kernel) (by decide +kernel) r51))

def a0 : Finset (Literal (Fin 5 × Fin 4)) := ∅

def a32 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false)}

def a128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false)}

def a512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false)}

def a2048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false)}

def a8192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false)}

def a32768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false)}

def a131072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false)}

def a524288 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false)}

def a2097152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false)}

def a8388608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false)}

def a536870912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false)}

def a2147483648 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false)}

def a8589934592 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false)}

def a34359738368 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false)}

def a137438953472 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false)}

def a549755813888 : Finset (Literal (Fin 5 × Fin 4)) := {((4,3),false)}

theorem r62 : RobS (insert first (PHP 5 4)) 5 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 4 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a0 a2 (by decide +kernel) r61)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a0 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a0 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a0 a32 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8 a32 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a0 a128 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8 a128 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a0 a512 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2 a512 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a0 a2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8 a2048 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a0 a8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8 a8192 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a0 a32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a8 a32768 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a0 a131072 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2 a131072 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a0 a524288 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8 a524288 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a0 a2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8 a2097152 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a0 a8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a8 a8388608 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a0 a33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a0 a134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a0 a536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217728 a536870912 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a0 a2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a134217728 a2147483648 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a0 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a33554432 a8589934592 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a0 a34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a134217728 a34359738368 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a0 a137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217728 a137438953472 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a0 a549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0312 first a134217728 a549755813888 (by decide +kernel) (by decide +kernel) r58))

#print axioms r62

end RUPResearch.KernelDominance5
