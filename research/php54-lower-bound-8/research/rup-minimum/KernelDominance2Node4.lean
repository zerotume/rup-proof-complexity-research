import KernelDominance2Node3

namespace RUPResearch.KernelDominance2

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8589967368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false)}

def a8589967400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((4,0),false)}

def a8589967496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,0),false)}

def a8589967880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((4,0),false)}

def a8589969416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((4,0),false)}

def a8589975560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,0),false)}

def a8590098440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,0),false)}

def a8590491656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((4,0),false)}

def a8592064520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8598355976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((4,0),false)}

def a8623521800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,0),false)}

def a8724185096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((4,0),false)}

def a42949705736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,1),false)}

def a43084457480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a146028920840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,2),false)}

def a558345781256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,3),false)}

theorem r64 : RobS (insert first (PHP 5 4)) 2 (↑a8589967368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589967368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589967368 a8589967370 (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r17))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589967368 a8589967370 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a8589967400 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967400 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8589967368 a8589967496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589967368 a8589967880 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967880 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8589969416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589969416 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589967368 a8589975560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975560 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a8590098440 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098440 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589967368 a8590491656 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491656 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8592064520 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8598331400 a8592064520 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a8589967368 a8598355976 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355976 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8589967368 a8623521800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589967368 a8724185096 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185096 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a9126838280 ((3,2),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a8589967368 a10737451016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451016 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a42949705736 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949705736) (by decide +kernel) (transport p5_40123 p4_1032 a2097674 a42949705736 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589967368 a146028920840 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146028920840) (by decide +kernel) (transport p5_40123 p4_0213 a8396810 a146028920840 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a8589967368 a558345781256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781256 a560501653610 (by decide +kernel) r17))

def a32904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false)}

def a33416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,3),false)}

def a41096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((1,3),false)}

def a163976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false)}

def a557192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,1),false)}

def a2130056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false)}

def a8421512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false)}

def a33587336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,0),false)}

def a536903816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,2),false)}

def a34359771272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,1),false)}

def a137438986376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,2),false)}

def a137977962650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r65 : RobS (insert first (PHP 5 4)) 2 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32904 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32904 a137977962650 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32904 a32904 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a8623653545 ((0,2),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a32904 a32904 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a33416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33416 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a34952 ((1,1),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a32904 a41096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41096 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a32904 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a163976 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163976 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a32904 a557192 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557192 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a32904 a2130056 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130056 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a32904 a8421512 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421512 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a33587336 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a32904 a134250632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a536903816 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903816 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a2147516552 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516552 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a32904 a8589967496 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a32904 a34359771272 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771272) (by decide +kernel) (transport p5_04123 p4_1302 a524810 a34359771272 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a32904 a137438986376 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438986376) (by decide +kernel) (transport p5_01423 p4_3120 a2097674 a137438986376 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32904 a549755846792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))

def a32898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false)}

def a34946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((1,3),false)}

def a41090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((1,3),false)}

def a163970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false)}

def a557186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false)}

def a2130050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,2),false)}

def a8421506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false)}

def a134250626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,1),false)}

def a536903810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,2),false)}

def a34359771266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,1),false)}

def a34494515366 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a137438986370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,2),false)}

theorem r66 : RobS (insert first (PHP 5 4)) 2 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32898 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32898 a32898 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a137977962650 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32898 a34494515366 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32898 a32898 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a33410 ((1,0),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a32898 a34946 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34946 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a41090 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41090 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a32898 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a163970 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163970 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a32898 a557186 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557186 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a32898 a2130050 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130050 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a32898 a8421506 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421506 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a33587330 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a134250626 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a536903810 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903810 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a2147516546 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516546 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a32898 a8589967490 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a34359771266 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771266) (by decide +kernel) (transport p5_01423 p4_3012 a2097674 a34359771266 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32898 a137438986370 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438986370) (by decide +kernel) (transport p5_01423 p4_3021 a2097674 a137438986370 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32898 a549755846786 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))

def a2184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false)}

def a2696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false)}

def a10376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,2),false)}

def a133256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false)}

def a526472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false)}

def a2099336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,2),false)}

def a8390792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,3),false)}

def a33556616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,0),false)}

def a536873096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,2),false)}

def a8589936776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,0),false)}

def a34359740552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,1),false)}

def a137438955656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,2),false)}

def a137977931930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r67 : RobS (insert first (PHP 5 4)) 2 (↑a2184 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2184 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2184 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2184 a137977931930 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2184 a2184 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a8623622825 ((0,2),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a2184 a2184 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a2696 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2696 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2184 a2184 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a10376 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10376 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2184 a34952 ((1,3),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a2184 a133256 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133256 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a526472 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526472 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a2099336 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099336 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a8390792 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390792 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2184 a33556616 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556616 a8623622825 (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a2184 a134219912 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219912 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a536873096 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873096 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a2147485832 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485832 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2184 a8589936776 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936776 a8623622825 (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a2184 a34359740552 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740552) (by decide +kernel) (transport p5_01423 p4_1302 a131594 a34359740552 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2184 a137438955656 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438955656) (by decide +kernel) (transport p5_01423 p4_1320 a2097674 a137438955656 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2184 a549755816072 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816072 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))

def a642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false)}

def a2690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false)}

def a8834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false)}

def a131714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false)}

def a524930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,1),false)}

def a2097794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,2),false)}

def a8389250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,3),false)}

def a134218370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,1),false)}

def a536871554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,2),false)}

def a34359739010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,1),false)}

def a34494483110 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a137438954114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,2),false)}

def a137977930394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r68 : RobS (insert first (PHP 5 4)) 2 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a642 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a642 a642 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a137977930394 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a642 a34494483110 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a642 a642 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a642 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a2690 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2690 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a642 a8834 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8834 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a642 a33410 ((1,3),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a642 a131714 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131714 a11425415810 (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a642 a524930 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524930 a34494483110 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a2097794 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097794 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a8389250 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389250 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a642 a33555074 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623653545 a8634565250 (by decide +kernel) (by decide +kernel) r27)))
  · exact Or.inl (branch_weaken a642 a134218370 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218370 a34494483110 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a536871554 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871554 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a2147484290 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484290 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a642 a8589935234 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623653545 a8634565250 (by decide +kernel) (by decide +kernel) r27)))
  · exact Or.inl (branch_weaken a642 a34359739010 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359739010) (by decide +kernel) (transport p5_01423 p4_0312 a2097674 a34359739010 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a642 a137438954114 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438954114) (by decide +kernel) (transport p5_01423 p4_0321 a2097674 a137438954114 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a642 a549755814530 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))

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

theorem r69 : RobS (insert first (PHP 5 4)) 2 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2088 a551911721066 (by decide +kernel) r25)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2088 a551911721066 ((0,0),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a8623622825 ((0,3),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a2088 a2600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2600 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2088 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a10280 ((1,2),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a2088 a34856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34856 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2088 a133160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133160 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a526376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2099240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099240 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a8390696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390696 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2088 a33556520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556520 a8623622825 (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a2088 a134219816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a536873000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873000 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2147485736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485736 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2088 a8589936680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936680 a8623622825 (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a2088 a34359740456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740456) (by decide +kernel) (transport p5_01423 p4_1203 a131594 a34359740456 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2088 a137438955560 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438955560) (by decide +kernel) (transport p5_01423 p4_1203 a524810 a137438955560 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2088 a549755815976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815976 a551911721066 (by decide +kernel) r25))

def a2058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false)}

def a10250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false)}

def a34826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,3),false)}

def a133130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false)}

def a526346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false)}

def a2099210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false)}

def a8390666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false)}

def a536872970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false)}

def a2147485706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,3),false)}

def a34359740426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,1),false)}

def a137438955530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,2),false)}

def a549755815946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,3),false)}

theorem r70 : RobS (insert first (PHP 5 4)) 2 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2058 a551911721066 (by decide +kernel) r25)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2058 a2058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a2058 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a551911721066 ((0,2),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a2058 a137977931930 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2058 a2570 ((1,0),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a2058 a2058 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a10250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10250 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a34826 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34826 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2058 a133130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a526346 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a2099210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a8390666 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2058 a33556490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a134219786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a536872970 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a2147485706 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a2058 a8589936650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a34359740426 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740426) (by decide +kernel) (transport p5_01423 p4_1023 a131594 a34359740426 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2058 a137438955530 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438955530) (by decide +kernel) (transport p5_01423 p4_1023 a2097674 a137438955530 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2058 a549755815946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r25))

def a549755822088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,3),false)}

def a549755822090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,3),false)}

def a549755822120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,3),false)}

def a549755822600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((4,3),false)}

def a549755824136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755854856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,3),false)}

def a549755953160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549756346376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((4,3),false)}

def a549757919240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549764210696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,3),false)}

def a549890039816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((4,3),false)}

def a551903305736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,3),false)}

def a551911727210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a558345756680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,3),false)}

def a584115560456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false),((4,3),false)}

def a584250336776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a687194775560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false),((4,3),false)}

theorem r71 : RobS (insert first (PHP 5 4)) 2 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755822088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755822088 a549755822090 (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755822088 a549755822090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822090 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822088 a549755822120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822120 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755822088 a549755822216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822216 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755822088 a549755822600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822600 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755822088 a549755824136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824136 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755822088 a549755854856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755854856 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755822088 a549755953160 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a549757913090 a549755953160 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a549755822088 a549756346376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756346376 a584250336776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250336776) (by decide +kernel) (transport p5_14023 p4_3021 a551911719530 a584250336776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549757919240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919240 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a549764210696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210696 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755822088 a549789376520 ((3,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a549755822088 a549890039816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890039816 a584250336776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250336776) (by decide +kernel) (transport p5_14023 p4_3021 a551911719530 a584250336776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a550292693000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292693000 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a551903305736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305736 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755822088 a558345756680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756680 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755822088 a584115560456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115560456) (by decide +kernel) (transport p5_40123 p4_1320 a2097674 a584115560456 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755822088 a687194775560 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687194775560) (by decide +kernel) (transport p5_41023 p4_2310 a2097674 a687194775560 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755822088 a549755822088 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755815938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,3),false)}

def a549755815970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,3),false)}

def a549755816450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,3),false)}

def a549755824130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755848706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,3),false)}

def a549755947010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,3),false)}

def a549756340226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,3),false)}

def a549764204546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,3),false)}

def a549789370370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,3),false)}

def a551903299586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,3),false)}

def a584115554306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,3),false)}

def a687194769410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false),((4,3),false)}

theorem r72 : RobS (insert first (PHP 5 4)) 2 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755815938 a549755815946 (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r25))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755815946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a549755815938 a549755815970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815970 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a549755815938 a549755816066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755815938 a549755816450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816450 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755824130 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824130 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755815938 a549755848706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755848706 a551911721066 (by decide +kernel) r25))
  · exact Or.inl (branch_weaken a549755815938 a549755947010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947010 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a549755815938 a549756340226 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549757913090 ((2,2),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a549755815938 a549764204546 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755815938 a549789370370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789370370 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a549755815938 a549890033666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a550292686850 ((3,2),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a549755815938 a551903299586 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903299586 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755815938 a558345750530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a584115554306 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115554306) (by decide +kernel) (transport p5_41023 p4_1302 a2097674 a584115554306 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755815938 a687194769410 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687194769410) (by decide +kernel) (transport p5_40123 p4_2301 a8396810 a687194769410 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8589942792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false)}

def a8589942824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,0),false)}

def a8589942920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((4,0),false)}

def a8589943304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((4,0),false)}

def a8589944840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((4,0),false)}

def a8590073864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,0),false)}

def a8590467080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((4,0),false)}

def a8592039944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,0),false)}

def a8623497224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false)}

def a8623628969 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false)}

def a8724160520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((4,0),false)}

def a42949681160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,1),false)}

def a146028896264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,0),false),((4,2),false)}

theorem r73 : RobS (insert first (PHP 5 4)) 2 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589942792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589942792 a8589942794 (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589942792 a8589942794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589942824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942824 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589942792 a8589942920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942920 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8589943304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589943304 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8589944840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589944840 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a8589975560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975560 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8590073864 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073864 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589942792 a8590467080 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590467080 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8592039944 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039944 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a8598331400 ((2,3),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a8589942792 a8623497224 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589942792 a8724160520 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724160520 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a9126813704 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813704 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589942792 a10737426440 ((3,3),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a8589942792 a8589942792 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589942792 a42949681160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949681160) (by decide +kernel) (transport p5_40123 p4_1023 a2097674 a42949681160 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589942792 a146028896264 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146028896264) (by decide +kernel) (transport p5_41023 p4_2013 a2097674 a146028896264 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589942792 a558345756680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756680 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false)}

def a33290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false)}

def a8389130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,3),false)}

def a536871434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,2),false)}

def a2147484170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,3),false)}

def a34359738890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,1),false)}

def a137438953994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,2),false)}

def a549755814410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,3),false)}

theorem r74 : RobS (insert first (PHP 5 4)) 2 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a522 a551911719530 (by decide +kernel) r26)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a522 a522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a522 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a522 a137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a522 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a2570 ((1,1),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a522 a8714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8714 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33290 a551911719530 (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a522 a131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a522 a524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097674 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389130 a551911719530 (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a522 a33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a522 a134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871434 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484170 a551911719530 (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a522 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a522 a34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359738890) (by decide +kernel) (transport p5_01423 p4_0123 a524810 a34359738890 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a522 a137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438953994) (by decide +kernel) (transport p5_01423 p4_0123 a2097674 a137438953994 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a522 a549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814410 a551911719530 (by decide +kernel) r26))

def a537395714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false)}

def a2147491848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false)}

def a2147491850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,3),false)}

def a2147491880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,3),false)}

def a2147492360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,3),false)}

def a2147493896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,3),false)}

def a2147524616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,3),false)}

def a2147622920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false)}

def a2148016136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,3),false)}

def a2149589000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false)}

def a2155880456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,3),false)}

def a2181046280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false)}

def a2684362760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((3,3),false)}

def a36507230216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,1),false)}

def a139586445320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,2),false)}

theorem r75 : RobS (insert first (PHP 5 4)) 2 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147491848 a2147491850 (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147491848 a2147491850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147491880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491880 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2147491848 a2147491976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491976 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2147491848 a2147492360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492360 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2147491848 a2147493896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493896 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147524616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147524616 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2147491848 a2147622920 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2149582850 a2147622920 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a2147491848 a2148016136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148016136 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2149589000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2155880456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880456 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a2147491848 a2181046280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2281709576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2684362760 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362760 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a10737426440 ((4,0),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a2147491848 a36507230216 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507230216) (by decide +kernel) (transport p5_04132 p4_1230 a537395714 a36507230216 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147491848 a139586445320 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a139586445320) (by decide +kernel) (transport p5_14032 p4_2130 a537395714 a139586445320 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147491848 a551903305736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305736 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r25)))

def a33562632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false)}

def a33562664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false)}

def a33562760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false)}

def a33563144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false)}

def a33564680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false)}

def a33595400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false)}

def a33693704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false)}

def a34086920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false)}

def a35659784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false)}

def a570433544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false)}

def a34393301000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false)}

def a137472516104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false)}

theorem r76 : RobS (insert first (PHP 5 4)) 2 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33562632 a33562634 (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33562632 a33562634 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33562664 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562664 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a33562632 a33562760 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562760 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33563144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33563144 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33564680 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33564680 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33595400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a33693704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a33562632 a34086920 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086920 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a35659784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a41951240 ((2,3),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a33562632 a33562632 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a167780360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a570433544 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433544 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a2181046280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a8623497224 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a33562632 a34393301000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393301000) (by decide +kernel) (transport p5_04312 p4_1023 a537395714 a34393301000 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33562632 a137472516104 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137472516104) (by decide +kernel) (transport p5_14302 p4_2013 a537395714 a137472516104 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33562632 a549789376520 ((4,3),false) (by decide +kernel) (by decide +kernel) r11)

def a536903688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false)}

def a536903690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,2),false)}

def a536903720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,2),false)}

def a536904200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,2),false)}

def a536905736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,2),false)}

def a536911880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,2),false)}

def a537034760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a537427976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,2),false)}

def a539000840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,2),false)}

def a545292296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,2),false)}

def a570458120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,2),false)}

def a2684387336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((3,3),false)}

def a34896642056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,1),false)}

def a137975857160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,2),false)}

theorem r77 : RobS (insert first (PHP 5 4)) 2 (↑a536903688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536903688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536903688 a536903690 (by decide +kernel) (cube_mono a536903690 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r21)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536903688 a536903690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903690 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a536903720 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903720 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a536903688 a536903816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903816 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536904200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536904200 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536905736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905736 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536911880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536911880 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a537034760 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a545261570 a537034760 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a536903688 a537427976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537427976 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a539000840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000840 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a545292296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292296 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a536903688 a570458120 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458120 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a671121416 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121416 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536903688 a536903688 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536903688 a2684387336 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387336 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a536903688 a9126838280 ((4,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a536903688 a34896642056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896642056) (by decide +kernel) (transport p5_04312 p4_1230 a537395714 a34896642056 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536903688 a137975857160 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137975857160) (by decide +kernel) (transport p5_34012 p4_2130 a537395714 a137975857160 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536903688 a550292717576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717576 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r21)))

def a536872962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false)}

def a536872994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,2),false)}

def a536873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,2),false)}

def a536873474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,2),false)}

def a536881154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,2),false)}

def a536905730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false)}

def a537004034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,2),false)}

def a537397250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false)}

def a538970114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false)}

def a570427394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,2),false)}

def a671090690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,2),false)}

def a2684356610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false)}

def a9126807554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,0),false)}

def a9160534274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a34896611330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,1),false)}

def a35031353510 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a137975826434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false)}

def a137977960994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r78 : RobS (insert first (PHP 5 4)) 2 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536872962 a536872970 (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536872962 a536872962 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536872970 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536872994 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872994 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536873090 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873090 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536873474 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873474 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536881154 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536881154 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536905730 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905730 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a537004034 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537004034 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8757838505 a9160534274 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a536872962 a537397250 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397250 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a538970114 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a545261570 ((2,3),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a536872962 a570427394 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427394 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a671090690 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090690 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a2684356610 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356610 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536872962 a9126807554 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807554 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8757838505 a9160534274 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a536872962 a34896611330 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896611330) (by decide +kernel) (transport p5_14032 p4_1023 a537395714 a34896611330 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536872962 a137975826434 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137975826434) (by decide +kernel) (transport p5_34012 p4_2013 a537395714 a137975826434 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a536872962 a550292686850 ((4,3),false) (by decide +kernel) (by decide +kernel) r13)

def a33587208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false)}

def a33587240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,0),false)}

def a33587720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,0),false)}

def a33589256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,0),false)}

def a33718280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false)}

def a34111496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,0),false)}

def a35684360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false)}

def a41975816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,0),false)}

def a2181070856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,3),false)}

def a34393325576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,1),false)}

def a137472540680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,2),false)}

theorem r79 : RobS (insert first (PHP 5 4)) 2 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33587208 a33587210 (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r22))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33587208 a33587210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33587240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587240 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a33587208 a33587336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a33587208 a33587720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587720 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33589256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33589256 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a33587208 a33595400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33718280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718280 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a33587208 a34111496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111496 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a35684360 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a41951240 a35684360 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a33587208 a41975816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975816 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a167804936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a570458120 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458120 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a2181070856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070856 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a33587208 a8623521800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a33587208 a34393325576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393325576) (by decide +kernel) (transport p5_04312 p4_1032 a537395714 a34393325576 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33587208 a137472540680 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137472540680) (by decide +kernel) (transport p5_30412 p4_0123 a2149582850 a137472540680 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a33587208 a549789401096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401096 a551945273450 (by decide +kernel) r22))

#print axioms r79

end RUPResearch.KernelDominance2
