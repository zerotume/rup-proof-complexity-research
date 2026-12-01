import KernelDominance7Node29

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a33554464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false)}

def a33554976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,0),false)}

def a33556512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,0),false)}

def a33562656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,0),false)}

def a34393292832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,1),false)}

theorem r480 : RobS (insert first (PHP 5 4)) 3 (↑a33554464 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554464 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554464 a33554466 (by decide +kernel) r264)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554464 a33554466 ((0,0),false) (by decide +kernel) (by decide +kernel) r264)
  · exact Or.inl (branch_weaken a33554464 a33554472 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554464 a33554464 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554464 a33554592 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554592 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554464 a33554976 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554976 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554464 a33556512 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33562632 a33556512 (by decide +kernel) (by decide +kernel) r371))
  · exact Or.inl (branch_weaken a33554464 a33562656 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562656 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a33587232 ((1,3),false) (by decide +kernel) (by decide +kernel) r352)
  · exact Or.inl (branch_weaken a33554464 a33685536 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685536 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554464 a34078752 ((2,1),false) (by decide +kernel) (by decide +kernel) r291)
  · exact Or.inl (branch_weaken a33554464 a35651616 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651616 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a41943072 ((2,3),false) (by decide +kernel) (by decide +kernel) r307)
  · exact Or.inl (branch_weaken a33554464 a33554464 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554464 a167772192 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a570425376 ((3,2),false) (by decide +kernel) (by decide +kernel) r257)
  · exact Or.inl (branch_weaken a33554464 a2181038112 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038112 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a8623489056 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489056 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554464 a34393292832 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393292832) (by decide +kernel) (transport p5_34012 p4_0123 a2099202 a34393292832 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a33554464 a137472507936 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507936 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554464 a549789368352 ((4,3),false) (by decide +kernel) (by decide +kernel) r269)

def a536870914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false)}

def a536871426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false)}

def a536879106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,2),false)}

def a34896609282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,1),false)}

theorem r481 : RobS (insert first (PHP 5 4)) 3 (↑a536870914 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536870914 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870914 a536870922 (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870914 a536870914 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870914 a536870922 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870914 a536870946 ((0,2),false) (by decide +kernel) (by decide +kernel) r263)
  · exact Or.inl (branch_weaken a536870914 a536871042 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870914 a536871426 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871426 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a536870914 a536872962 ((1,1),false) (by decide +kernel) (by decide +kernel) r372)
  · exact Or.inl (branch_weaken a536870914 a536879106 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879106 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870914 a536903682 ((1,3),false) (by decide +kernel) (by decide +kernel) r353)
  · exact Or.inl (branch_weaken a536870914 a537001986 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001986 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a536870914 a537395202 ((2,1),false) (by decide +kernel) (by decide +kernel) r292)
  · exact Or.inl (branch_weaken a536870914 a538968066 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968066 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870914 a545259522 ((2,3),false) (by decide +kernel) (by decide +kernel) r308)
  · exact Or.inl (branch_weaken a536870914 a570425346 ((3,0),false) (by decide +kernel) (by decide +kernel) r258)
  · exact Or.inl (branch_weaken a536870914 a671088642 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a536870914 a536870914 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870914 a2684354562 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354562 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a536870914 a9126805506 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805506 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a536870914 a34896609282 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34896609282) (by decide +kernel) (transport p5_04312 p4_0123 a2099202 a34896609282 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a536870914 a137975824386 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824386 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870914 a550292684802 ((4,3),false) (by decide +kernel) (by decide +kernel) r270)

def a524296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false)}

def a524808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false)}

def a526344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false)}

def a532488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false)}

def a557064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false)}

def a34360262664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,1),false)}

theorem r482 : RobS (insert first (PHP 5 4)) 3 (↑a524296 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524296 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524296 a524298 (by decide +kernel) r288)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524296 a524298 ((0,0),false) (by decide +kernel) (by decide +kernel) r288)
  · exact Or.inl (branch_weaken a524296 a524296 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524296 a524328 ((0,2),false) (by decide +kernel) (by decide +kernel) r287)
  · exact Or.inl (branch_weaken a524296 a524424 ((0,3),false) (by decide +kernel) (by decide +kernel) r286)
  · exact Or.inl (branch_weaken a524296 a524808 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524808 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a526344 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a532488 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a557064 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557064 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a655368 ((2,0),false) (by decide +kernel) (by decide +kernel) r279)
  · exact Or.inl (branch_weaken a524296 a524296 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524296 a2621448 ((2,2),false) (by decide +kernel) (by decide +kernel) r278)
  · exact Or.inl (branch_weaken a524296 a8912904 ((2,3),false) (by decide +kernel) (by decide +kernel) r277)
  · exact Or.inl (branch_weaken a524296 a34078728 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a134742024 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a537395208 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395208 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a2148007944 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524296 a8590458888 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a524296 a34360262664 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262664) (by decide +kernel) (transport p5_02413 p4_1023 a131586 a34360262664 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a524296 a137439477768 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a524296 a549756338184 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) r386))

def a8388616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false)}

def a8389128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false)}

def a8390664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false)}

def a8421384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false)}

def a34368126984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,1),false)}

theorem r483 : RobS (insert first (PHP 5 4)) 3 (↑a8388616 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388616 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388616 a8388618 (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388616 a8388618 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388616 a8388616 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388616 a8388648 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388616 a8388744 ((0,3),false) (by decide +kernel) (by decide +kernel) r314)
  · exact Or.inl (branch_weaken a8388616 a8389128 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8390658 a8389128 (by decide +kernel) (by decide +kernel) r378))
  · exact Or.inl (branch_weaken a8388616 a8390664 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390664 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388616 a8396808 ((1,2),false) (by decide +kernel) (by decide +kernel) r375)
  · exact Or.inl (branch_weaken a8388616 a8421384 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421384 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388616 a8519688 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388616 a8912904 ((2,1),false) (by decide +kernel) (by decide +kernel) r277)
  · exact Or.inl (branch_weaken a8388616 a10485768 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485768 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388616 a8388616 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388616 a41943048 ((3,0),false) (by decide +kernel) (by decide +kernel) r276)
  · exact Or.inl (branch_weaken a8388616 a142606344 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388616 a545259528 ((3,2),false) (by decide +kernel) (by decide +kernel) r275)
  · exact Or.inl (branch_weaken a8388616 a2155872264 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388616 a8598323208 ((4,0),false) (by decide +kernel) (by decide +kernel) r335)
  · exact Or.inl (branch_weaken a8388616 a34368126984 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368126984) (by decide +kernel) (transport p5_04213 p4_1302 a524802 a34368126984 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8388616 a137447342088 ((4,2),false) (by decide +kernel) (by decide +kernel) r332)
  · exact Or.inl (branch_weaken a8388616 a549764202504 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r390))

def a2097160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false)}

def a2097672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false)}

def a2099208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false)}

def a2105352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false)}

def a34361835528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false)}

theorem r484 : RobS (insert first (PHP 5 4)) 3 (↑a2097160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097160 a2097162 (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097160 a2097162 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097160 a2097160 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097160 a2097192 ((0,2),false) (by decide +kernel) (by decide +kernel) r315)
  · exact Or.inl (branch_weaken a2097160 a2097288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097160 a2097672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2099202 a2097672 (by decide +kernel) (by decide +kernel) r379))
  · exact Or.inl (branch_weaken a2097160 a2099208 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2105352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097160 a2129928 ((1,3),false) (by decide +kernel) (by decide +kernel) r374)
  · exact Or.inl (branch_weaken a2097160 a2228232 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a2621448 ((2,1),false) (by decide +kernel) (by decide +kernel) r278)
  · exact Or.inl (branch_weaken a2097160 a2097160 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097160 a10485768 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485768 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a35651592 ((3,0),false) (by decide +kernel) (by decide +kernel) r282)
  · exact Or.inl (branch_weaken a2097160 a136314888 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097160 a538968072 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968072 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097160 a2149580808 ((3,3),false) (by decide +kernel) (by decide +kernel) r280)
  · exact Or.inl (branch_weaken a2097160 a8592031752 ((4,0),false) (by decide +kernel) (by decide +kernel) r336)
  · exact Or.inl (branch_weaken a2097160 a34361835528 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34361835528) (by decide +kernel) (transport p5_04213 p4_1203 a524802 a34361835528 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2097160 a137441050632 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097160 a549757911048 ((4,3),false) (by decide +kernel) (by decide +kernel) r331)

def a131080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false)}

def a131592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false)}

def a133128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false)}

def a34359869448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false)}

theorem r485 : RobS (insert first (PHP 5 4)) 3 (↑a131080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131080 a131082 (by decide +kernel) r316)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131080 a131082 ((0,0),false) (by decide +kernel) (by decide +kernel) r316)
  · exact Or.inl (branch_weaken a131080 a131080 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131080 a131112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131080 a131208 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131080 a131592 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131592 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131080 a133128 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a139272 ((1,2),false) (by decide +kernel) (by decide +kernel) r377)
  · exact Or.inl (branch_weaken a131080 a163848 ((1,3),false) (by decide +kernel) (by decide +kernel) r376)
  · exact Or.inl (branch_weaken a131080 a131080 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131080 a655368 ((2,1),false) (by decide +kernel) (by decide +kernel) r279)
  · exact Or.inl (branch_weaken a131080 a2228232 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228232 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a8519688 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a33685512 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131080 a134348808 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131080 a537001992 ((3,2),false) (by decide +kernel) (by decide +kernel) r283)
  · exact Or.inl (branch_weaken a131080 a2147614728 ((3,3),false) (by decide +kernel) (by decide +kernel) r281)
  · exact Or.inl (branch_weaken a131080 a8590065672 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131080 a34359869448 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869448) (by decide +kernel) (transport p5_04213 p4_1023 a524802 a34359869448 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a131080 a137439084552 ((4,2),false) (by decide +kernel) (by decide +kernel) r334)
  · exact Or.inl (branch_weaken a131080 a549755944968 ((4,3),false) (by decide +kernel) (by decide +kernel) r333)

def a524416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false)}

def a524928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false)}

def a526464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false)}

def a532608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false)}

def a557184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false)}

def a34360262784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,1),false)}

theorem r486 : RobS (insert first (PHP 5 4)) 3 (↑a524416 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524416 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524416 a524418 (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524416 a524418 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a524424 ((0,1),false) (by decide +kernel) (by decide +kernel) r286)
  · exact Or.inl (branch_weaken a524416 a524448 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a524448 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a524416 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524416 a524928 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a557058 a524928 (by decide +kernel) (by decide +kernel) r381))
  · exact Or.inl (branch_weaken a524416 a526464 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526464 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a532608 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a557088 a532608 (by decide +kernel) (by decide +kernel) r380))
  · exact Or.inl (branch_weaken a524416 a557184 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557184 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a655488 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a524416 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524416 a2621568 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a8913024 ((2,3),false) (by decide +kernel) (by decide +kernel) r293)
  · exact Or.inl (branch_weaken a524416 a34078848 ((3,0),false) (by decide +kernel) (by decide +kernel) r285)
  · exact Or.inl (branch_weaken a524416 a134742144 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a537395328 ((3,2),false) (by decide +kernel) (by decide +kernel) r284)
  · exact Or.inl (branch_weaken a524416 a2148008064 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524416 a8590459008 ((4,0),false) (by decide +kernel) (by decide +kernel) r329)
  · exact Or.inl (branch_weaken a524416 a34360262784 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262784) (by decide +kernel) (transport p5_24013 p4_1302 a524802 a34360262784 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a524416 a137439477888 ((4,2),false) (by decide +kernel) (by decide +kernel) r325)
  · exact Or.inl (branch_weaken a524416 a549756338304 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a524320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false)}

def a524832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false)}

def a526368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false)}

def a532512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false)}

def a34360262688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,1),false)}

theorem r487 : RobS (insert first (PHP 5 4)) 3 (↑a524320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524320 a524322 (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524320 a524322 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524320 a524328 ((0,1),false) (by decide +kernel) (by decide +kernel) r287)
  · exact Or.inl (branch_weaken a524320 a524320 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524320 a524448 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a524448 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524320 a524832 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a532482 a524832 (by decide +kernel) (by decide +kernel) r382))
  · exact Or.inl (branch_weaken a524320 a526368 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526368 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524320 a532512 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532512 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a524320 a557088 ((1,3),false) (by decide +kernel) (by decide +kernel) r380)
  · exact Or.inl (branch_weaken a524320 a655392 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655392 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a524320 a524320 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524320 a2621472 ((2,2),false) (by decide +kernel) (by decide +kernel) r294)
  · exact Or.inl (branch_weaken a524320 a8912928 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912928 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a524320 a34078752 ((3,0),false) (by decide +kernel) (by decide +kernel) r291)
  · exact Or.inl (branch_weaken a524320 a134742048 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742048 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524320 a537395232 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395232 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a524320 a2148007968 ((3,3),false) (by decide +kernel) (by decide +kernel) r289)
  · exact Or.inl (branch_weaken a524320 a8590458912 ((4,0),false) (by decide +kernel) (by decide +kernel) r330)
  · exact Or.inl (branch_weaken a524320 a34360262688 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262688) (by decide +kernel) (transport p5_24013 p4_1203 a524802 a34360262688 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a524320 a137439477792 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477792 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a524320 a549756338208 ((4,3),false) (by decide +kernel) (by decide +kernel) r326)

def a524290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false)}

def a526338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false)}

def a34360262658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false)}

theorem r488 : RobS (insert first (PHP 5 4)) 3 (↑a524290 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a524290 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524290 a524298 (by decide +kernel) r288)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524290 a524290 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524290 a524298 ((0,1),false) (by decide +kernel) (by decide +kernel) r288)
  · exact Or.inl (branch_weaken a524290 a524322 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a524418 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a524802 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a524290 a526338 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a532482 ((1,2),false) (by decide +kernel) (by decide +kernel) r382)
  · exact Or.inl (branch_weaken a524290 a557058 ((1,3),false) (by decide +kernel) (by decide +kernel) r381)
  · exact Or.inl (branch_weaken a524290 a655362 ((2,0),false) (by decide +kernel) (by decide +kernel) r303)
  · exact Or.inl (branch_weaken a524290 a524290 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524290 a2621442 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a524290 a8912898 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a524290 a34078722 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a524290 a134742018 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a524290 a537395202 ((3,2),false) (by decide +kernel) (by decide +kernel) r292)
  · exact Or.inl (branch_weaken a524290 a2148007938 ((3,3),false) (by decide +kernel) (by decide +kernel) r290)
  · exact Or.inl (branch_weaken a524290 a8590458882 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a524290 a34360262658 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360262658) (by decide +kernel) (transport p5_24013 p4_1023 a524802 a34360262658 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a524290 a137439477762 ((4,2),false) (by decide +kernel) (by decide +kernel) r340)
  · exact Or.inl (branch_weaken a524290 a549756338178 ((4,3),false) (by decide +kernel) (by decide +kernel) r339)

def a8388736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false)}

def a8389248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,3),false)}

def a8390784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,3),false)}

def a8396928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,3),false)}

def a8421504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false)}

def a34368127104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,1),false)}

theorem r489 : RobS (insert first (PHP 5 4)) 3 (↑a8388736 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388736 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388736 a8388738 (by decide +kernel) r318)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388736 a8388738 ((0,0),false) (by decide +kernel) (by decide +kernel) r318)
  · exact Or.inl (branch_weaken a8388736 a8388744 ((0,1),false) (by decide +kernel) (by decide +kernel) r314)
  · exact Or.inl (branch_weaken a8388736 a8388768 ((0,2),false) (by decide +kernel) (by decide +kernel) r317)
  · exact Or.inl (branch_weaken a8388736 a8388736 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388736 a8389248 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389248 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a8388736 a8390784 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390784 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a8388736 a8396928 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396928 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a8388736 a8421504 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421504 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a8519808 ((2,0),false) (by decide +kernel) (by decide +kernel) r297)
  · exact Or.inl (branch_weaken a8388736 a8913024 ((2,1),false) (by decide +kernel) (by decide +kernel) r293)
  · exact Or.inl (branch_weaken a8388736 a10485888 ((2,2),false) (by decide +kernel) (by decide +kernel) r295)
  · exact Or.inl (branch_weaken a8388736 a8388736 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388736 a41943168 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a142606464 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a545259648 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259648 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a2155872384 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a8388736 a8598323328 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a34368127104 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368127104) (by decide +kernel) (transport p5_02413 p4_3102 a524802 a34368127104 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8388736 a137447342208 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342208 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8388736 a549764202624 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))

def a2097184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false)}

def a2097696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,2),false)}

def a2099232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,2),false)}

def a2105376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false)}

def a2129952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false)}

def a34361835552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,1),false)}

theorem r490 : RobS (insert first (PHP 5 4)) 3 (↑a2097184 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097184 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097184 a2097186 (by decide +kernel) r320)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097184 a2097186 ((0,0),false) (by decide +kernel) (by decide +kernel) r320)
  · exact Or.inl (branch_weaken a2097184 a2097192 ((0,1),false) (by decide +kernel) (by decide +kernel) r315)
  · exact Or.inl (branch_weaken a2097184 a2097184 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097184 a2097312 ((0,3),false) (by decide +kernel) (by decide +kernel) r319)
  · exact Or.inl (branch_weaken a2097184 a2097696 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097696 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a2097184 a2099232 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099232 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a2097184 a2105376 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105376 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a2129952 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129952 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a2097184 a2228256 ((2,0),false) (by decide +kernel) (by decide +kernel) r298)
  · exact Or.inl (branch_weaken a2097184 a2621472 ((2,1),false) (by decide +kernel) (by decide +kernel) r294)
  · exact Or.inl (branch_weaken a2097184 a2097184 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097184 a10485792 ((2,3),false) (by decide +kernel) (by decide +kernel) r296)
  · exact Or.inl (branch_weaken a2097184 a35651616 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651616 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a136314912 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314912 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a538968096 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968096 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a2097184 a2149580832 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580832 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a8592031776 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031776 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097184 a34361835552 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34361835552) (by decide +kernel) (transport p5_02413 p4_2103 a524802 a34361835552 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2097184 a137441050656 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050656 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a2097184 a549757911072 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911072 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2097280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false)}

def a2097792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false)}

def a2099328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false)}

def a2105472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false)}

def a2130048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false)}

def a34361835648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,1),false)}

theorem r491 : RobS (insert first (PHP 5 4)) 3 (↑a2097280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097280 a2097282 (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097280 a2097282 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097280 a2097288 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097280 a2097312 ((0,2),false) (by decide +kernel) (by decide +kernel) r319)
  · exact Or.inl (branch_weaken a2097280 a2097280 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097280 a2097792 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2129922 a2097792 (by decide +kernel) (by decide +kernel) r384))
  · exact Or.inl (branch_weaken a2097280 a2099328 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2129928 a2099328 (by decide +kernel) (by decide +kernel) r374))
  · exact Or.inl (branch_weaken a2097280 a2105472 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105472 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097280 a2130048 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130048 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097280 a2228352 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228352 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097280 a2621568 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097280 a2097280 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097280 a10485888 ((2,3),false) (by decide +kernel) (by decide +kernel) r295)
  · exact Or.inl (branch_weaken a2097280 a35651712 ((3,0),false) (by decide +kernel) (by decide +kernel) r304)
  · exact Or.inl (branch_weaken a2097280 a136315008 ((3,1),false) (by decide +kernel) (by decide +kernel) r299)
  · exact Or.inl (branch_weaken a2097280 a538968192 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968192 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097280 a2149580928 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580928 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2097280 a8592031872 ((4,0),false) (by decide +kernel) (by decide +kernel) r323)
  · exact Or.inl (branch_weaken a2097280 a34361835648 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34361835648) (by decide +kernel) (transport p5_42013 p4_1230 a2099202 a34361835648 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2097280 a137441050752 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050752 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097280 a549757911168 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911168 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8388640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false)}

def a8389152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false)}

def a8390688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false)}

def a8396832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false)}

def a8421408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false)}

def a34368127008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,1),false)}

theorem r492 : RobS (insert first (PHP 5 4)) 3 (↑a8388640 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388640 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388640 a8388642 (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388640 a8388642 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388640 a8388648 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388640 a8388640 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388640 a8388768 ((0,3),false) (by decide +kernel) (by decide +kernel) r317)
  · exact Or.inl (branch_weaken a8388640 a8389152 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8396802 a8389152 (by decide +kernel) (by decide +kernel) r385))
  · exact Or.inl (branch_weaken a8388640 a8390688 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8396808 a8390688 (by decide +kernel) (by decide +kernel) r375))
  · exact Or.inl (branch_weaken a8388640 a8396832 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396832 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8388640 a8421408 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421408 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388640 a8519712 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519712 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8388640 a8912928 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912928 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8388640 a10485792 ((2,2),false) (by decide +kernel) (by decide +kernel) r296)
  · exact Or.inl (branch_weaken a8388640 a8388640 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388640 a41943072 ((3,0),false) (by decide +kernel) (by decide +kernel) r307)
  · exact Or.inl (branch_weaken a8388640 a142606368 ((3,1),false) (by decide +kernel) (by decide +kernel) r300)
  · exact Or.inl (branch_weaken a8388640 a545259552 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259552 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8388640 a2155872288 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872288 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388640 a8598323232 ((4,0),false) (by decide +kernel) (by decide +kernel) r324)
  · exact Or.inl (branch_weaken a8388640 a34368127008 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368127008) (by decide +kernel) (transport p5_40213 p4_1230 a2099202 a34368127008 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8388640 a137447342112 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342112 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8388640 a549764202528 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202528 a551911719018 (by decide +kernel) r390))

def a131200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false)}

def a131712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false)}

def a133248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false)}

def a139392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false)}

def a163968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false)}

def a34359869568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,1),false)}

theorem r493 : RobS (insert first (PHP 5 4)) 3 (↑a131200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131200 a131202 (by decide +kernel) r321)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131200 a131202 ((0,0),false) (by decide +kernel) (by decide +kernel) r321)
  · exact Or.inl (branch_weaken a131200 a131208 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131200 a131232 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a131232 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131200 a131200 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131200 a131712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131712 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131200 a133248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a163848 a133248 (by decide +kernel) (by decide +kernel) r376))
  · exact Or.inl (branch_weaken a131200 a139392 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a163872 a139392 (by decide +kernel) (by decide +kernel) r383))
  · exact Or.inl (branch_weaken a131200 a163968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163968 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a131200 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131200 a655488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a2228352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228352 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a8519808 ((2,3),false) (by decide +kernel) (by decide +kernel) r297)
  · exact Or.inl (branch_weaken a131200 a33685632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131200 a134348928 ((3,1),false) (by decide +kernel) (by decide +kernel) r301)
  · exact Or.inl (branch_weaken a131200 a537002112 ((3,2),false) (by decide +kernel) (by decide +kernel) r305)
  · exact Or.inl (branch_weaken a131200 a2147614848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131200 a8590065792 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131200 a34359869568 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869568) (by decide +kernel) (transport p5_24013 p4_0132 a2099202 a34359869568 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a131200 a137439084672 ((4,2),false) (by decide +kernel) (by decide +kernel) r327)
  · exact Or.inl (branch_weaken a131200 a549755945088 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a131104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false)}

def a131616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false)}

def a133152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false)}

def a139296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false)}

def a34359869472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,1),false)}

theorem r494 : RobS (insert first (PHP 5 4)) 3 (↑a131104 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131104 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131104 a131106 (by decide +kernel) r322)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131104 a131106 ((0,0),false) (by decide +kernel) (by decide +kernel) r322)
  · exact Or.inl (branch_weaken a131104 a131112 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131104 a131104 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131104 a131232 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a131232 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131104 a131616 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131616 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131104 a133152 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139272 a133152 (by decide +kernel) (by decide +kernel) r377))
  · exact Or.inl (branch_weaken a131104 a139296 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139296 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a131104 a163872 ((1,3),false) (by decide +kernel) (by decide +kernel) r383)
  · exact Or.inl (branch_weaken a131104 a131104 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131104 a655392 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655392 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a131104 a2228256 ((2,2),false) (by decide +kernel) (by decide +kernel) r298)
  · exact Or.inl (branch_weaken a131104 a8519712 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519712 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a131104 a33685536 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685536 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131104 a134348832 ((3,1),false) (by decide +kernel) (by decide +kernel) r302)
  · exact Or.inl (branch_weaken a131104 a537002016 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002016 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a131104 a2147614752 ((3,3),false) (by decide +kernel) (by decide +kernel) r309)
  · exact Or.inl (branch_weaken a131104 a8590065696 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065696 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a131104 a34359869472 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869472) (by decide +kernel) (transport p5_24013 p4_0123 a2099202 a34359869472 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a131104 a137439084576 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084576 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a131104 a549755944992 ((4,3),false) (by decide +kernel) (by decide +kernel) r328)

def a131074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false)}

def a133122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false)}

def a139266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false)}

def a163842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false)}

def a34359869442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,1),false)}

theorem r495 : RobS (insert first (PHP 5 4)) 3 (↑a131074 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a131074 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131074 a131082 (by decide +kernel) r316)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131074 a131074 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131074 a131082 ((0,1),false) (by decide +kernel) (by decide +kernel) r316)
  · exact Or.inl (branch_weaken a131074 a131106 ((0,2),false) (by decide +kernel) (by decide +kernel) r322)
  · exact Or.inl (branch_weaken a131074 a131202 ((0,3),false) (by decide +kernel) (by decide +kernel) r321)
  · exact Or.inl (branch_weaken a131074 a131586 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a131074 a133122 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a131074 a139266 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139266 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a131074 a163842 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163842 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a131074 a131074 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131074 a655362 ((2,1),false) (by decide +kernel) (by decide +kernel) r303)
  · exact Or.inl (branch_weaken a131074 a2228226 ((2,2),false) (by decide +kernel) (by decide +kernel) r311)
  · exact Or.inl (branch_weaken a131074 a8519682 ((2,3),false) (by decide +kernel) (by decide +kernel) r310)
  · exact Or.inl (branch_weaken a131074 a33685506 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a131074 a134348802 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a131074 a537001986 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001986 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a131074 a2147614722 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a131074 a8590065666 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a131074 a34359869442 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359869442) (by decide +kernel) (transport p5_02413 p4_0123 a524802 a34359869442 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a131074 a137439084546 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a131074 a549755944962 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r495

end RUPResearch.KernelDominance7
