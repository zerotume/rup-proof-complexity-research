import KernelDominance4Node2

namespace RUPResearch.KernelDominance4

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a549789368320 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,3),false)}

def a549789368322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,3),false)}

def a549789368328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,3),false)}

def a549789368352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,3),false)}

def a549789368448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,3),false)}

def a549789368832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,3),false)}

def a549789370368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,3),false)}

def a549789376512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,3),false)}

def a549789401088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,3),false)}

def a549789499392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,3),false)}

def a549789892608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,3),false)}

def a549791465472 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,3),false)}

def a549797756928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,3),false)}

def a549923586048 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,3),false)}

def a550326239232 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,3),false)}

def a551936851968 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,3),false)}

def a584149106688 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false),((4,3),false)}

def a687228321792 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,2),false),((4,3),false)}

def a725883159042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r48 : RobS (insert first (PHP 5 4)) 3 (↑a549789368320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549789368320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789368320 a549789368322 (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789368320 a549789368322 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789368328 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a549890031618 a549789368328 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a549789368320 a549789368352 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a549890031618 a549789368352 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a549789368320 a549789368448 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549789368320 a549789368832 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368832 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_41023 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789370368 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a549890031618 a549789370368 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a549789368320 a549789376512 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a549890031618 a549789376512 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a549789368320 a549789401088 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401088 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549789368320 a549789499392 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_42013 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789892608 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a549890031618 a549789892608 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a549789368320 a549791465472 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a549890031618 a549791465472 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a549789368320 a549797756928 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756928 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549789368320 a549789368320 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368320 a549923586048 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549789368320 a550326239232 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239232 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549789368320 a551936851968 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551936851968) (by decide +kernel) (transport p5_34012 p4_3012 a522 a551936851968 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549789368320 a558379302912 ((4,0),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a549789368320 a584149106688 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106688 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a687228321792 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321792 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789368320 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a34393292800 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false)}

def a34393292802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,1),false)}

def a34393292808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false)}

def a34393292832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,1),false)}

def a34393293312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,1),false)}

def a34393294848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,1),false)}

def a34393300992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,1),false)}

def a34393325568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,1),false)}

def a34393423872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,1),false)}

def a34393817088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false)}

def a34395389952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,1),false)}

def a34401681408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false)}

def a34527510528 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false)}

def a34930163712 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,1),false)}

def a36540776448 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,1),false)}

def a37145282568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a171832246272 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false),((4,2),false)}

theorem r49 : RobS (insert first (PHP 5 4)) 3 (↑a34393292800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34393292800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34393292800 a34393292802 (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34393292800 a34393292802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34393292808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292808 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34393292832 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a137573171202 a34393292832 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a34393292800 a34393292928 ((0,3),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a34393292800 a34393293312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393293312 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_41023 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34393294848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393294848 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31024 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34393300992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a137573171202 a34393300992 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a34393292800 a34393325568 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34393292928 a34393325568 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a34393292800 a34393423872 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393423872 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_42013 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34393817088 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_32014 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a34395389952 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a137573171202 a34395389952 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a34393292800 a34401681408 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a34393292928 a34401681408 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a34393292800 a34393292800 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292800 a34527510528 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a8757706752 a34527510528 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a34393292800 a34930163712 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163712 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a36540776448 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a36540776448) (by decide +kernel) (transport p5_34012 p4_0312 a8202 a36540776448 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a34393292800 a42983227392 ((4,0),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a34393292800 a34393292800 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292800 a171832246272 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246272 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34393292800 a584149106688 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106688 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a167772160 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false)}

def a167772168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false)}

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

theorem r50 : RobS (insert first (PHP 5 4)) 3 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772160 a167772162 (by decide +kernel) r28)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772160 a167772162 ((0,0),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a167772160 a167772168 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a167772162 a167772168 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a167772160 a167772192 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a167772160 a167772672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772162 a167772672 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a167772160 a167774208 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a167772162 a167774208 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a167772160 a167780352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167804928 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804928 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a167772160 a167903232 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a167772162 a167903232 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a167772160 a168296448 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a167772162 a168296448 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a167772160 a169869312 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_32014 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a176160768 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a551542620288 ((3,2),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a167772160 a140024750112 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a167772160 a8757706752 ((4,0),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a167772160 a34527510528 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a8757706752 a34527510528 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a167772160 a137606725632 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a549923586048 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) r43))

def a131586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false)}

def a549755814016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,3),false)}

def a549755814024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,3),false)}

def a549755814048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,3),false)}

def a549755814528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,3),false)}

def a549755816064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,3),false)}

def a549755822208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,3),false)}

def a549755846784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,3),false)}

def a549755945088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,3),false)}

def a549756338304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,3),false)}

def a549757911168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,3),false)}

def a549764202624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,3),false)}

def a549890031744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,3),false)}

def a550292684928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,3),false)}

def a551903297664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,3),false)}

def a551910277248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911713408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

def a584115552384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false),((4,3),false)}

def a687194767488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,2),false),((4,3),false)}

theorem r51 : RobS (insert first (PHP 5 4)) 3 (↑a549755814016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755814016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814016 a549755814018 (by decide +kernel) r24)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814016 a549755814018 ((0,0),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a549755814016 a549755814024 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a549755814018 a549755814024 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a549755814016 a549755814048 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a549755814018 a549755814048 (by decide +kernel) (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a549755814016 a549755814016 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814016 a549755814528 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814528 a551911713408 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911713408) (by decide +kernel) (transport p5_10234 p4_0123 a551911719018 a551911713408 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549755816064 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816064 a551911713408 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911713408) (by decide +kernel) (transport p5_10234 p4_1023 a551911719018 a551911713408 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549755822208 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822208 a551911713408 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911713408) (by decide +kernel) (transport p5_10234 p4_2013 a551911719018 a551911713408 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549755846784 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846784 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549755945088 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549756338304 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_1023 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549757911168 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911168 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_2013 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549764202624 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911713408) (by decide +kernel) (transport p5_10234 p4_0123 a551911719018 a551911713408 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549789368448 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549755814016 a549890031744 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549755814016 a550292684928 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684928 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549755814016 a551903297664 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551903297664) (by decide +kernel) (transport p5_03412 p4_3012 a131586 a551903297664 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a549755814016 a558345748608 ((4,0),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a549755814016 a584115552384 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a558345748608 a584115552384 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a549755814016 a687194767488 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a558345748608 a687194767488 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a549755814016 a549755814016 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a524802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false)}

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

def a8724152448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false)}

def a9126805632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false)}

def a10737418368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,0),false)}

def a146028888192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,2),false)}

theorem r52 : RobS (insert first (PHP 5 4)) 3 (↑a8589934720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934720 a8589934722 (by decide +kernel) r25)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934720 a8589934722 ((0,0),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a8589934720 a8589934728 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934720 a8589934752 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934752 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_2103 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934720 a8589934720 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934720 a8589935232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935232 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934720 a8589936768 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a34359771138 a8589936768 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a8589934720 a8589942912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a34359771138 a8589942912 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a8589934720 a8589967488 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8590065792 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) (learned_transport p5_02134 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934720 a8590459008 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a34359771138 a8590459008 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a8589934720 a8592031872 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a34359771138 a8592031872 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a8589934720 a8598323328 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40213 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8623489152 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934720 a8724152448 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a34393292928 a8724152448 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589934720 a9126805632 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a34393292928 a9126805632 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8589934720 a10737418368 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a10737418368) (by decide +kernel) (transport p5_03412 p4_3012 a524802 a10737418368 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8589934720 a8589934720 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934720 a42949673088 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673088 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a146028888192 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888192 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a558345748608 ((4,3),false) (by decide +kernel) (by decide +kernel) r21)

def a549755813890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,3),false)}

def a549755813898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,3),false)}

def a549755813922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,3),false)}

def a549755814402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,3),false)}

def a549755822082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,3),false)}

def a549755846658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,3),false)}

def a549755944962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,3),false)}

def a549756338178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,3),false)}

def a549757911042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,3),false)}

def a549764202498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,3),false)}

def a550292684802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,3),false)}

def a551903297538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,3),false)}

def a584115552258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false),((4,3),false)}

def a687194767362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false),((4,3),false)}

theorem r53 : RobS (insert first (PHP 5 4)) 3 (↑a549755813890 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813890 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813890 a549755813898 (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813890 a549755813890 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813890 a549755813898 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a549755813890 a549755813922 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a549755813890 a549755814018 ((0,3),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a549755813890 a549755814402 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549755815938 ((1,1),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a549755813890 a549755822082 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a549755815938 a549755822082 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a549755813890 a549755846658 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846658 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a549755813890 a549755944962 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40213 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549756338178 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a549755815938 a549756338178 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a549755813890 a549757911042 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a549755815938 a549757911042 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a549755813890 a549764202498 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a549755813890 a549789368322 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549890031618 ((3,1),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a549755813890 a550292684802 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a549890031618 a550292684802 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a549755813890 a551903297538 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551903297538) (by decide +kernel) (transport p5_34012 p4_3012 a524802 a551903297538 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a549755813890 a558345748482 ((4,0),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a549755813890 a584115552258 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552258 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a687194767362 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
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

def a8724152322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false)}

def a9126805506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false)}

def a10737418242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false)}

def a11425415682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a146028888066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,2),false)}

theorem r54 : RobS (insert first (PHP 5 4)) 3 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934594 a8589934602 (by decide +kernel) r26)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a8589934602 ((0,1),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a8589934594 a8589934626 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8589934602 a8589934626 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a8589934594 a8589934722 ((0,3),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a8589934594 a8589935106 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8589936642 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8589942786 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942786 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8589967362 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967362 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8590065666 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8590458882 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8592031746 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_2103 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8598323202 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8623489026 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8589934594 a8724152322 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934594 a9126805506 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805506 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_2130 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934594 a10737418242 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a10737418242) (by decide +kernel) (transport p5_04312 p4_0312 a524802 a10737418242 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a42949672962 ((4,1),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a8589934594 a146028888066 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a42949672962 a146028888066 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a8589934594 a558345748482 ((4,3),false) (by decide +kernel) (by decide +kernel) r22)

def a34359738370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false)}

def a34359738378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false)}

def a34359738402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,1),false)}

def a34359738498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false)}

def a34359738882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,1),false)}

def a34359740418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false)}

def a34359746562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,1),false)}

def a34359869442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,1),false)}

def a34360262658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false)}

def a34361835522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,1),false)}

def a34368126978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,1),false)}

def a34493956098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false)}

def a34494482598 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a34896609282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,1),false)}

def a36507222018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,1),false)}

def a171798691842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false),((4,2),false)}

theorem r55 : RobS (insert first (PHP 5 4)) 3 (↑a34359738370 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34359738370 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738370 a34359738378 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a8589934602 a34359738378 (by decide +kernel) (by decide +kernel) r26))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738370 a34359738370 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738370 a34359738378 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a8589934602 a34359738378 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a34359738370 a34359738402 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738402 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a34359738370 a34359738498 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738498 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a34359738370 a34359738882 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738882 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738370 a34359740418 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740418 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a34359738370 a34359746562 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137438955522 a34359746562 (by decide +kernel) (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a34359738370 a34359771138 ((1,3),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a34359738370 a34359869442 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869442 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40213 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738370 a34360262658 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262658 a34494482598 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a34359738370 a34361835522 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a137438955522 a34361835522 (by decide +kernel) (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a34359738370 a34368126978 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a34359771138 a34368126978 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a34359738370 a34393292802 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738370 a34493956098 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a34359738370 a34896609282 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137573171202 a34896609282 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a34359738370 a36507222018 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a36507222018) (by decide +kernel) (transport p5_04312 p4_0132 a2099202 a36507222018 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a34359738370 a42949672962 ((4,0),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a34359738370 a34359738370 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738370 a171798691842 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691842 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34359738370 a584115552258 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552258 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false)}

def a2178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false)}

def a8322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false)}

def a131202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false)}

def a524418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false)}

def a2097282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false)}

def a8388738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false)}

def a134217858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false)}

def a536871042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false)}

def a2147483778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false)}

def a137438953602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,2),false)}

theorem r56 : RobS (insert first (PHP 5 4)) 3 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a130 a137977929882 (by decide +kernel) r44)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a130 a130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a137977929882 ((0,1),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a130 a34494482598 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a130 a130 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a642 ((1,0),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a130 a2178 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a130 a8322 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8322 a137977929882 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a130 a32898 ((1,3),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a130 a131202 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a642 a131202 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a130 a524418 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a130 a2097282 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a130 a8388738 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32898 a8388738 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a130 a33554562 ((3,0),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a130 a134217858 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a130 a536871042 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a130 a2147483778 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2147483778) (by decide +kernel) (transport p5_03124 p4_3012 a522 a2147483778 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a130 a8589934722 ((4,0),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a130 a34359738498 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738498 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a130 a137438953602 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a130 a549755814018 ((4,3),false) (by decide +kernel) (by decide +kernel) r24)

def a10 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false)}

def a2058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false)}

def a32778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false)}

def a131082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false)}

def a524298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false)}

def a2097162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false)}

def a8388618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false)}

def a134217738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false)}

def a536870922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false)}

def a2147483658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false)}

def a137438953482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,2),false)}

theorem r57 : RobS (insert first (PHP 5 4)) 3 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10 a10 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a10 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35))
  · exact Or.inl (branch_weaken a10 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a10 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a10 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a522 a2058 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a10 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a10 a32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a10 a131082 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a522 a131082 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a10 a524298 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_1023 first a522 a524298 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a10 a2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a10 a8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a10 a33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a10 a134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a33554442 a134217738 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a10 a536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a10 a2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2147483658) (by decide +kernel) (transport p5_03124 p4_0132 a8202 a2147483658 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a10 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a10 a34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a8589934602 a34359738378 (by decide +kernel) (by decide +kernel) r26))
  · exact Or.inl (branch_weaken a10 a137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a10 a549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))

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

def a2181038082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false)}

def a137472507906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,2),false)}

theorem r58 : RobS (insert first (PHP 5 4)) 3 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554434 a33554442 (by decide +kernel) r32)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554434 a33554434 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a33554442 ((0,1),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a33554434 a33554466 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a33554442 a33554466 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a33554434 a33554562 ((0,3),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a33554434 a33554946 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a33556482 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a33562626 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562626 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a33587202 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a33685506 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a34078722 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a35651586 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_2103 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a41943042 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a33554434 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a167772162 ((3,1),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a33554434 a570425346 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a167772162 a570425346 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a33554434 a2181038082 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2181038082) (by decide +kernel) (transport p5_30124 p4_0312 a522 a2181038082 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a33554434 a8623489026 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554434 a34393292802 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554434 a137472507906 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554434 a549789368322 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a33554560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false)}

def a33554568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false)}

def a33554592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false)}

def a33555072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false)}

def a33556608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false)}

def a33562752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false)}

def a33587328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false)}

def a33685632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false)}

def a34078848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false)}

def a35651712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false)}

def a41943168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false)}

def a570425472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false)}

def a2181038208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false)}

def a137472508032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,2),false)}

theorem r59 : RobS (insert first (PHP 5 4)) 3 (↑a33554560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554560 a33554562 (by decide +kernel) r31)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554560 a33554562 ((0,0),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a33554560 a33554568 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554560 a33554592 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554592 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_2103 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554560 a33554560 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554560 a33555072 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555072 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554560 a33556608 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a134250498 a33556608 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a33554560 a33562752 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a134250498 a33562752 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a33554560 a33587328 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587328 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a33554560 a33685632 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) (learned_transport p5_02134 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554560 a34078848 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a134250498 a34078848 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a33554560 a35651712 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a134250498 a35651712 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a33554560 a41943168 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a33554560 a33554560 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554560 a167772288 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a33554560 a570425472 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425472 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a33554560 a2181038208 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2181038208) (by decide +kernel) (transport p5_30124 p4_3012 a522 a2181038208 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a33554560 a8623489152 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a33554560 a34393292928 ((4,1),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a33554560 a137472508032 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34393292928 a137472508032 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a33554560 a549789368448 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) r43))

def a134217730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false)}

def a134217762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false)}

def a134218242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false)}

def a134219778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false)}

def a134225922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false)}

def a134348802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false)}

def a134742018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false)}

def a136314882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false)}

def a142606338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false)}

def a671088642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false)}

def a2281701378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false)}

theorem r60 : RobS (insert first (PHP 5 4)) 3 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217730 a134217738 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a33554442 a134217738 (by decide +kernel) (by decide +kernel) r32))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217730 a134217730 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a134217738 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a33554442 a134217738 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a134217730 a134217762 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a134217730 a134217858 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a134217730 a134218242 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134219778 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a134217730 a134225922 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a536872962 a134225922 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a134217730 a134250498 ((1,3),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a134217730 a134348802 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30214 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134742018 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a134217730 a136314882 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a536872962 a136314882 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a134217730 a142606338 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a134250498 a142606338 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a134217730 a167772162 ((3,0),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a134217730 a134217730 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a671088642 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a2281701378 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2281701378) (by decide +kernel) (transport p5_30124 p4_1302 a8202 a2281701378 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a134217730 a8724152322 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a34493956098 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a134217730 a137573171202 ((4,2),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a134217730 a549890031618 ((4,3),false) (by decide +kernel) (by decide +kernel) r30)

def a32896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false)}

def a32904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false)}

def a32928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false)}

def a33408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false)}

def a34944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false)}

def a41088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false)}

def a163968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false)}

def a557184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false)}

def a2130048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false)}

def a8421504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false)}

def a134250624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false)}

def a536903808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,2),false)}

def a2147516544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,3),false)}

def a34359771264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,1),false)}

def a137438986368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,2),false)}

theorem r61 : RobS (insert first (PHP 5 4)) 3 (↑a32896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32896 a32898 (by decide +kernel) r34)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32896 a32898 ((0,0),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a32896 a32904 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a32898 a32904 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a32896 a32928 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a32898 a32928 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a32896 a32896 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32896 a33408 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32898 a33408 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a32896 a34944 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a32898 a34944 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a32896 a41088 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a32898 a41088 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a32896 a32896 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32896 a163968 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163968 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a557184 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557184 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_1023 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a2130048 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130048 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_2013 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a8421504 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421504 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a32896 a33587328 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587328 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a32896 a134250624 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250624 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a32896 a536903808 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903808 a551542620288 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a32896 a2147516544 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2147516544) (by decide +kernel) (transport p5_01324 p4_3012 a131586 a2147516544 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a32896 a8589967488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a34359771264 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771264 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_1023 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a137438986368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_2013 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a549755846784 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846784 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a32770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false)}

def a32802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false)}

def a33282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false)}

def a34818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false)}

def a40962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false)}

def a163842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false)}

def a557058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false)}

def a2129922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false)}

def a8421378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false)}

def a536903682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false)}

def a2147516418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,3),false)}

def a137438986242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,2),false)}

theorem r62 : RobS (insert first (PHP 5 4)) 3 (↑a32770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32770 a32778 (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32770 a32770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32770 a32778 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a32770 a32802 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a32770 a32898 ((0,3),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a32770 a33282 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a642 a33282 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a32770 a34818 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a32770 a40962 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a40962 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a32770 a32770 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32770 a163842 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163842 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a32770 a557058 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8390658 a557058 (by decide +kernel) (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a32770 a2129922 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a8390658 a2129922 (by decide +kernel) (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a32770 a8421378 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421378 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a32770 a33587202 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a32770 a134250498 ((3,1),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a32770 a536903682 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134250498 a536903682 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a32770 a2147516418 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2147516418) (by decide +kernel) (transport p5_13024 p4_3012 a524802 a2147516418 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a32770 a8589967362 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967362 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a32770 a34359771138 ((4,1),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a32770 a137438986242 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359771138 a137438986242 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a32770 a549755846658 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846658 a551911719018 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a551911719018) (by decide +kernel) RUPResearch.KernelBase.r35)))

def a514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false)}

def a546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false)}

def a2562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false)}

def a8706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false)}

def a2097666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false)}

def a8389122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false)}

def a536871426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false)}

def a2147484162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false)}

def a137438953986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,2),false)}

theorem r63 : RobS (insert first (PHP 5 4)) 3 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a514 a522 (by decide +kernel) r38)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a514 a514 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a522 ((0,1),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a514 a546 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a522 a546 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a514 a642 ((0,3),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a514 a514 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a2562 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a514 a8706 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a522 a8706 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a514 a33282 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a642 a33282 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a514 a131586 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a524802 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a514 a2097666 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097666 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_2103 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a514 a8389122 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389122 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a514 a33554946 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a514 a134218242 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a536871426 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871426 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_2130 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a2147484162 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2147484162) (by decide +kernel) (transport p5_01324 p4_0312 a524802 a2147484162 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a514 a8589935106 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a514 a34359738882 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738882 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a137438953986 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953986 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a549755814402 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,0),true)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r63

end RUPResearch.KernelDominance4
