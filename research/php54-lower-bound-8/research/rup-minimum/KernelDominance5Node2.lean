import KernelDominance5Node1

namespace RUPResearch.KernelDominance5

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a536872962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false)}

def a536872970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false)}

def a536872994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,2),false)}

def a536873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,2),false)}

def a536873474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,2),false)}

def a536881154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,2),false)}

def a536905730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false)}

def a537004034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,2),false)}

def a537397250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false)}

def a538970114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false)}

def a545261570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false)}

def a570427394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,2),false)}

def a671090690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,2),false)}

def a2684356610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false)}

def a9126807554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,0),false)}

def a9160534274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a34896611330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,1),false)}

def a137975826434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false)}

def a137977931930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a137977960994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r32 : RobS (insert first (PHP 5 4)) 2 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536872962 a536872970 (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536872962 a536872962 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536872970 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a536872962 a536872994 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872994 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a536873090 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873090 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a536872962 a536873474 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873474 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536881154 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536881154 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a536872962 a536905730 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905730 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a537004034 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537004034 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8757838505 a9160534274 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a536872962 a537397250 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397250 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a536872962 a538970114 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a545261570 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2149582850 a545261570 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a536872962 a570427394 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427394 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a671090690 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090690 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a2684356610 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356610 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a9126807554 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807554 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8757838505 a9160534274 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a536872962 a34896611330 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896611330 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a536872962 a137975826434 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975826434 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a550292686850 ((4,3),false) (by decide +kernel) (by decide +kernel) r5)

def a2088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false)}

def a2600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false)}

def a34856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,3),false)}

def a133160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false)}

def a526376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false)}

def a2099240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,2),false)}

def a8390696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,3),false)}

def a33556520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,0),false)}

def a536873000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,2),false)}

def a2147485736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,3),false)}

def a8589936680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,0),false)}

def a34359740456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,1),false)}

def a37145282600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a137438955560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,2),false)}

def a137977961000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a549755815976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,3),false)}

theorem r33 : RobS (insert first (PHP 5 4)) 2 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2088 a551911721066 (by decide +kernel) r15)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2088 a551911721066 ((0,0),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a8623622825 ((0,3),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a2088 a2600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2600 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911721066 a137977961000 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2088 a2088 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a10280 ((1,2),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a2088 a34856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34856 a551911721066 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a2088 a133160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133160 a34504837160 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911721066 a34504837160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2088 a526376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2099240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099240 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911721066 a137977961000 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2088 a8390696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390696 a551911721066 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a2088 a33556520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556520 a8623622825 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a2088 a134219816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911721066 a34504837160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2088 a536873000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873000 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911721066 a137977961000 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2088 a2147485736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485736 a551911721066 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a2088 a8589936680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936680 a8623622825 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a2088 a34359740456 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740456 a34504837160 (by decide +kernel) (learned_transport p5_20143 p4_0231 first a551911721066 a34504837160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2088 a137438955560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955560 a137977961000 (by decide +kernel) (learned_transport p5_10243 p4_0132 first a551911721066 a137977961000 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2088 a549755815976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815976 a551911721066 (by decide +kernel) r15))

def a2058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false)}

def a10250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false)}

def a34826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,3),false)}

def a133130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false)}

def a526346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false)}

def a2099210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false)}

def a8390666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false)}

def a2147485706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,3),false)}

def a8589936650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,0),false)}

def a34359740426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,1),false)}

def a137438955530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,2),false)}

def a549755815946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,3),false)}

theorem r34 : RobS (insert first (PHP 5 4)) 2 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2058 a551911721066 (by decide +kernel) r15)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2058 a2058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a2058 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a551911721066 ((0,2),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a2058 a137977931930 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a2058 a2570 ((1,0),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a2058 a2058 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a10250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10250 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2058 a34826 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34826 a551911721066 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a2058 a133130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2058 a526346 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a2099210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2058 a8390666 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0321 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2058 a33556490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a134219786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2058 a536872970 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2058 a2147485706 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a2058 a8589936650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a34359740426 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740426 a34504837130 (by decide +kernel) (learned_transport p5_20143 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2058 a137438955530 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) (learned_transport p5_01243 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2058 a549755815946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r15))

def a522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false)}

def a8714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false)}

def a33290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false)}

def a131594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false)}

def a524810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,1),false)}

def a2097674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,2),false)}

def a8389130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,3),false)}

def a536871434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,2),false)}

def a2147484170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,3),false)}

def a8589935114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,0),false)}

def a34359738890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,1),false)}

def a137438953994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,2),false)}

def a137977930394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a549755814410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,3),false)}

theorem r35 : RobS (insert first (PHP 5 4)) 2 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a522 a551911719530 (by decide +kernel) r16)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a522 a522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a522 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a522 a137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719530 a137977930394 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a522 a522 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a2570 ((1,1),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a522 a8714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8714 a137977930394 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719530 a137977930394 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33290 a551911719530 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a522 a131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a522 a524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719530 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097674 a137977930394 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719530 a137977930394 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389130 a551911719530 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a522 a33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a522 a134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719530 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871434 a137977930394 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719530 a137977930394 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484170 a551911719530 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a522 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) (learned_transport p5_20143 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a522 a34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738890 a34494522890 (by decide +kernel) (learned_transport p5_10243 p4_0231 first a551911719530 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953994 a137977930394 (by decide +kernel) (learned_transport p5_01243 p4_0132 first a551911719530 a137977930394 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814410 a551911719530 (by decide +kernel) r16))

def a11425415682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425415714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425415810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425423874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425939970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11427512834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433804290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a561181229570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r36 : RobS (insert first (PHP 5 4)) 2 (↑a11425415682 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a11425415682 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415682 a11425415690 (by decide +kernel) r9)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415690 ((0,1),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a11425415682 a11425415714 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a11425415690 a11425415714 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a11425415682 a11425415810 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a11425415690 a11425415810 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425417730 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a11425415690 a11425417730 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a11425415682 a11425423874 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a11425415690 a11425423874 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a11425415682 a11425448450 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a11425415690 a11425448450 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425939970 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a11425415690 a11425939970 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a11425415682 a11427512834 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a11425415690 a11427512834 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a11425415682 a11433804290 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a11425415690 a11433804290 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inr (branch_weaken a11425415682 a11425415682 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a45785154050 ((4,1),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a11425415682 a148864369154 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a45785154050 a148864369154 (by decide +kernel) (by decide +kernel) r8))
  · exact Or.inl (branch_weaken a11425415682 a561181229570 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a45785154050 a561181229570 (by decide +kernel) (by decide +kernel) r8))

def a551911719018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911850090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912243306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913816170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a560501653610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a586271457386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a689350672490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r37 : RobS (insert first (PHP 5 4)) 2 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911719018 a551911719530 (by decide +kernel) r16)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719018 a551911719018 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719530 ((1,0),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a551911719018 a551911721066 ((1,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a551911719018 a551911727210 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911850090 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a551911719530 a551911850090 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a551911719018 a551912243306 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a551911721066 a551912243306 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a551911719018 a551913816170 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a551911721066 a551913816170 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551945273450 ((3,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a551911719018 a552045936746 ((3,1),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a551911719018 a552448589930 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a560501653610 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a551945273450 a560501653610 (by decide +kernel) (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a551911719018 a586271457386 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a552045936746 a586271457386 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a551911719018 a689350672490 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552045936746 a689350672490 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8623620777 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false)}

def a8623653545 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8624145065 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8625717929 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8632009385 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a9160491689 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a10771104425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a42983359145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a558379434665 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

theorem r38 : RobS (insert first (PHP 5 4)) 2 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623620777 a8623622825 (by decide +kernel) r17)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623620777 a8623620777 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623622825 ((1,1),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a8623620777 a8623628969 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8623620777 a8623653545 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8623622825 a8623653545 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8624145065 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8623622825 a8624145065 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8623620777 a8625717929 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a8623622825 a8625717929 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8623620777 a8632009385 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0312 first a8623622825 a8632009385 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8757838505 ((3,1),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a8623620777 a9160491689 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8757838505 a9160491689 (by decide +kernel) (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8623620777 a10771104425 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8757838505 a10771104425 (by decide +kernel) (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a42983359145 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a8757838505 a42983359145 (by decide +kernel) (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8623620777 a146062574249 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8623620777 a558379434665 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0312 first a8757838505 a558379434665 (by decide +kernel) (by decide +kernel) r12))

def a8396808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false)}

def a8396810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false)}

def a8396840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,3),false)}

def a8396936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false)}

def a8397320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,3),false)}

def a8398856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,3),false)}

def a8429576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,3),false)}

def a8527880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false)}

def a8921096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,3),false)}

def a10493960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((2,3),false)}

def a142614536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,1),false)}

def a545267720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,2),false)}

def a8598331400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false)}

def a34368135176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,1),false)}

def a34502911496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a34504845320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137447350280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,2),false)}

def a137985925160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137986318490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a549764210696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,3),false)}

theorem r39 : RobS (insert first (PHP 5 4)) 2 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8396808 a8396810 (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8396808 a8396810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8396840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396840 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8396936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396936 a137986318490 (by decide +kernel) (learned_transport p5_02134 p4_0312 first a551911721066 a137986318490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8397320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8397320 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8398856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398856 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8429576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8429576 a34502911496 (by decide +kernel) (learned_transport p5_12034 p4_0321 first a551911721066 a34502911496 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8527880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527880 a137985925160 (by decide +kernel) (learned_transport p5_20134 p4_0132 first a551911721066 a137985925160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8921096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921096 a137985925160 (by decide +kernel) (learned_transport p5_20134 p4_0132 first a551911721066 a137985925160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a10493960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10493960 a34504845320 (by decide +kernel) (learned_transport p5_21034 p4_0231 first a551911721066 a34504845320 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a41951240 ((3,0),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a8396808 a142614536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142614536 a34502911496 (by decide +kernel) (learned_transport p5_12034 p4_0321 first a551911721066 a34502911496 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a545267720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267720 a137986318490 (by decide +kernel) (learned_transport p5_02134 p4_0312 first a551911721066 a137986318490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a2155880456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880456 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a8598331400 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a41951240 a8598331400 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a8396808 a34368135176 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368135176 a34502911496 (by decide +kernel) (learned_transport p5_12043 p4_0321 first a551911721066 a34502911496 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a137447350280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350280 a137986318490 (by decide +kernel) (learned_transport p5_02143 p4_0312 first a551911721066 a137986318490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8396808 a549764210696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210696 a551911727210 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))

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

def a8592033794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false)}

def a8625760514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a34361837570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false)}

def a34496579750 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a137441052674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false)}

def a549757913090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,3),false)}

theorem r40 : RobS (insert first (PHP 5 4)) 2 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099202 a2099210 (by decide +kernel) (cube_mono a2099210 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099202 a2099202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099330 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2099202 a2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099714 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2107394 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911721066 a137977931930 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2099202 a2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623490 a34496579750 (by decide +kernel) (learned_transport p5_02134 p4_0231 first a551911721066 a34496579750 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653634 a8625760514 (by decide +kernel) (learned_transport p5_12034 p4_0213 first a8623622825 a8625760514 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a2099202 a136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a2099202 a8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033794 a8625760514 (by decide +kernel) (learned_transport p5_12043 p4_0213 first a8623622825 a8625760514 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a2099202 a34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361837570 a34504837130 (by decide +kernel) (learned_transport p5_20143 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977960994 (by decide +kernel) (learned_transport p5_10243 p4_0132 first a551911719530 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a2149582850 a549757913090 (by decide +kernel) (by decide +kernel) r14))

def a671088640 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false)}

def a671088642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false)}

def a671088672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false)}

def a671088768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false)}

def a671089152 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,2),false)}

def a671090688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,2),false)}

def a671096832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,2),false)}

def a671121408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,2),false)}

def a671219712 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false)}

def a671612928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false)}

def a673185792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false)}

def a679477248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false)}

def a9261023232 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,0),false)}

def a138110042112 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,2),false)}

def a550426902528 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,3),false)}

def a551542620288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r41 : RobS (insert first (PHP 5 4)) 3 (↑a671088640 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a671088640 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088640 a671088642 (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r36))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088640 a671088642 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a671088640 a671088648 ((0,1),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a671088640 a671088672 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a671088648 a671088672 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a671088640 a671088768 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a671088640 a671089152 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671089152 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a671088640 a671090688 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a671088648 a671090688 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a671088640 a671096832 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a671088648 a671096832 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a671088640 a671121408 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121408 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a671088640 a671219712 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219712 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a671088640 a671612928 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a671088648 a671612928 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a671088640 a673185792 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a671088648 a673185792 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a671088640 a679477248 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477248 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_32014 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a671088640 a551542620288 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a671088640 a671088640 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088640 a671088640 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088640 a11425415682 ((3,3),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a671088640 a9261023232 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023232 a11425415682 (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a671088640 a35030827008 ((4,1),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a671088640 a138110042112 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a35030827008 a138110042112 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a671088640 a550426902528 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902528 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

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

def a137606725632 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,2),false)}

def a140024750112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a549923586048 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,3),false)}

theorem r42 : RobS (insert first (PHP 5 4)) 3 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772160 a167772162 (by decide +kernel) r25)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772160 a167772162 ((0,0),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a167772160 a167772168 ((0,1),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a167772160 a167772192 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772162 a167772672 (by decide +kernel) (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a167772160 a167774208 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772168 a167774208 (by decide +kernel) (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a167772160 a167780352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167804928 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167903232 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a167772162 a167903232 (by decide +kernel) (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a167772160 a168296448 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a167772168 a168296448 (by decide +kernel) (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a167772160 a169869312 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_32014 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a176160768 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_32014 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a551542620288 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a167772160 a140024750112 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a167772160 a8757706752 ((4,0),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a167772160 a34527510528 ((4,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a167772160 a137606725632 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a549923586048 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a34493956096 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false)}

def a34493956098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false)}

def a34493956104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,1),false)}

def a34493956128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,1),false)}

def a34493956224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,1),false)}

def a34493956608 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,1),false)}

def a34493958144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,1),false)}

def a34493964288 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,1),false)}

def a34493988864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,1),false)}

def a34494087168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false)}

def a34494480384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,1),false)}

def a34494482598 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494522888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34496053248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,1),false)}

def a34502344704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,1),false)}

def a34504837128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a36641439744 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false)}

def a43083890688 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,1),false)}

def a171932909568 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false),((4,2),false)}

def a584249769984 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false),((4,3),false)}

theorem r43 : RobS (insert first (PHP 5 4)) 3 (↑a34493956096 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34493956096 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34493956096 a34493956098 (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34493956096 a34493956098 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34493956104 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956104 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34493956128 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956128 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34493956224 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956224 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0321 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34493956608 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956608 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34493958144 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493958144 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34493964288 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493964288 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34493988864 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493988864 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0321 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34494087168 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494087168 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34494480384 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494480384 a34494482598 (by decide +kernel) (learned_transport p5_02134 p4_0231 first a551911719018 a34494482598 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34496053248 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496053248 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34502344704 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502344704 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0321 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a34493956096 a34527510528 ((3,0),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a34493956096 a34493956096 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34493956096 a35030827008 ((3,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a34493956096 a36641439744 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a35030827008 a36641439744 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a34493956096 a43083890688 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a34527510528 a43083890688 (by decide +kernel) (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a34493956096 a34493956096 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34493956096 a171932909568 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a35030827008 a171932909568 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a34493956096 a584249769984 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0132 first a35030827008 a584249769984 (by decide +kernel) (by decide +kernel) r18))

def a137573171200 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,2),false)}

def a137573171208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,2),false)}

def a137573171232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,2),false)}

def a137573171328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,2),false)}

def a137573171712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,2),false)}

def a137573173248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,2),false)}

def a137573179392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,2),false)}

def a137573203968 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,2),false)}

def a137573302272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false)}

def a137573695488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,2),false)}

def a137575268352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,2),false)}

def a137581559808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,2),false)}

def a139720654848 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,2),false)}

def a146163105792 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,2),false)}

def a687328985088 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,2),false),((4,3),false)}

def a713099315208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r44 : RobS (insert first (PHP 5 4)) 3 (↑a137573171200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137573171200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171200 a137573171202 (by decide +kernel) r26)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171200 a137573171202 ((0,0),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a137573171200 a137573171208 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573171232 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573171328 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a550292684808 a137573171328 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a137573171200 a137573171712 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573171202 a137573171712 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a137573171200 a137573173248 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173248 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573179392 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179392 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573203968 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a550292684808 a137573203968 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a137573171200 a137573302272 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a137573171202 a137573302272 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a137573171200 a137573695488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_42013 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137575268352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_32014 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137581559808 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a550292684808 a137581559808 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a137573171200 a137606725632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573171200 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171200 a138110042112 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a35030827008 a138110042112 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a137573171200 a139720654848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654848 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a146163105792 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105792 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a171932909568 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a35030827008 a171932909568 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a137573171200 a137573171200 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171200 a687328985088 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985088 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a34393292800 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false)}

def a34393292802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,1),false)}

def a34393292808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false)}

def a34393292832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,1),false)}

def a34393292928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false)}

def a34393293312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,1),false)}

def a34393294848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,1),false)}

def a34393300992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,1),false)}

def a34393325568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,1),false)}

def a34393423872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,1),false)}

def a34393817088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false)}

def a34395389952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,1),false)}

def a34401681408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false)}

def a34930163712 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,1),false)}

def a36540776448 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,1),false)}

def a37145282568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a42983227392 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,1),false)}

def a171832246272 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false),((4,2),false)}

def a584149106688 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false),((4,3),false)}

def a725883159042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r45 : RobS (insert first (PHP 5 4)) 3 (↑a34393292800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34393292800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34393292800 a34393292802 (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0123 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34393292800 a34393292802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0123 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a34393292800 a34393292808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292808 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34393292832 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137472507912 a34393292832 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a34393292800 a34393292928 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a137472507912 a34393292928 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a34393292800 a34393293312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393293312 a725883159042 (by decide +kernel) (learned_transport p5_10243 p4_0123 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a34393292800 a34393294848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393294848 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31024 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34393300992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137472507912 a34393300992 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a34393292800 a34393325568 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a137472507912 a34393325568 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a34393292800 a34393423872 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393423872 a725883159042 (by decide +kernel) (learned_transport p5_20143 p4_0123 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a34393292800 a34393817088 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_32014 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34395389952 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a137472507912 a34395389952 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a34393292800 a34401681408 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a137472507912 a34401681408 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a34393292800 a34393292800 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292800 a34527510528 ((3,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a34393292800 a34930163712 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163712 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a36540776448 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776448 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0321 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a42983227392 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a8757706752 a42983227392 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a34393292800 a34393292800 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292800 a171832246272 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246272 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0123 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a34393292800 a584149106688 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106688 a725883159042 (by decide +kernel) (learned_transport p5_01243 p4_0132 first a11425415682 a725883159042 (by decide +kernel) (by decide +kernel) r36)))

def a8623489024 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false)}

def a8623489026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false)}

def a8623489032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false)}

def a8623489056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false)}

def a8623489152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false)}

def a8623489536 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false)}

def a8623491072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false)}

def a8623497216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false)}

def a8623521792 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false)}

def a8623620096 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false)}

def a8623663362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8624013312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false)}

def a8625586176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false)}

def a8631877632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false)}

def a8634565122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a9160359936 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false)}

def a10770972672 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false)}

def a146062442496 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,2),false)}

def a558379302912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,3),false)}

theorem r46 : RobS (insert first (PHP 5 4)) 3 (↑a8623489024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8623489024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623489024 a8623489026 (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8623489024 a8623489026 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a8623489024 a8623489032 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a8623489024 a8623489056 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489056 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a8623489024 a8623489152 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a8623489024 a8623489536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489536 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a8623489024 a8623491072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623491072 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a8623489024 a8623497216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497216 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a8623489024 a8623521792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521792 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0312 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a8623489024 a8623620096 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a8623489024 a8624013312 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a8623489024 a8625586176 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586176 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a8623489024 a8631877632 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_0312 first a8623620777 a8634565122 (by decide +kernel) (by decide +kernel) r38)))
  · exact Or.inl (branch_weaken a8623489024 a8623489024 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623489024 a8757706752 ((3,1),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a8623489024 a9160359936 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8757706752 a9160359936 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8623489024 a10770972672 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8757706752 a10770972672 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8623489024 a8623489024 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623489024 a42983227392 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a8757706752 a42983227392 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8623489024 a146062442496 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757706752 a146062442496 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8623489024 a558379302912 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0312 first a8757706752 a558379302912 (by decide +kernel) (by decide +kernel) r20))

def a134217736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false)}

def a134217864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false)}

def a134218248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false)}

def a134219784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false)}

def a134225928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false)}

def a134250504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false)}

def a134348808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false)}

def a134742024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false)}

def a136314888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false)}

def a142606344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false)}

def a2281701384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false)}

def a8724152328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,0),false)}

def a549890031624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,3),false)}

theorem r47 : RobS (insert first (PHP 5 4)) 3 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217736 a134217738 (by decide +kernel) r28)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217736 a134217738 ((0,0),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a134217768 ((0,2),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a134217736 a134217864 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a134217768 a134217864 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a134217736 a134218248 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218248 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a134219784 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a134225928 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a134250504 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250504 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0321 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a134348808 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a134742024 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a136314888 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a142606344 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) (learned_transport p5_20134 p4_0321 first a551911719018 a34504837128 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a167772168 ((3,0),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a671088648 ((3,2),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a134217736 a2281701384 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a671088648 a2281701384 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a134217736 a8724152328 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a34493956104 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956104 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719018 a34494522888 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a134217736 a137573171208 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a549890031624 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0321 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r47

end RUPResearch.KernelDominance5
