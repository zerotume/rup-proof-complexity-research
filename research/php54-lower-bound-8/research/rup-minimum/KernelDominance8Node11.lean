import KernelDominance8Node10

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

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

def a9160359936 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false)}

def a42983227392 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,1),false)}

def a146062442496 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,2),false)}

theorem r176 : RobS (insert first (PHP 5 4)) 3 (↑a8623489024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8623489024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623489024 a8623489026 (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8623489024 a8623489026 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a8623489024 a8623489032 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8623489024 a8623489056 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489056 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8623489024 a8623489152 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8623489024 a8623489536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489536 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8623489024 a8623491072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623491072 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a8623489024 a8623497216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497216 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a8623489024 a8623521792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521792 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a8623489024 a8623620096 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a8623489024 a8624013312 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8623489024 a8625586176 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586176 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8623489024 a8631877632 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8623489024 a8623489024 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623489024 a8757706752 ((3,1),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a8623489024 a9160359936 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a9160359936) (by decide +kernel) (transport p5_34012 p4_0213 a522 a9160359936 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8623489024 a10770972672 ((3,3),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a8623489024 a8623489024 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623489024 a42983227392 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42983227392) (by decide +kernel) (transport p5_43012 p4_0123 a522 a42983227392 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8623489024 a146062442496 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757706752 a146062442496 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a8623489024 a558379302912 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10770972672 a558379302912 (by decide +kernel) (by decide +kernel) r62))

def a137472507904 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,2),false)}

def a137472507906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,2),false)}

def a137472507936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,2),false)}

def a137472508416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,2),false)}

def a137472509952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,2),false)}

def a137472516096 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,2),false)}

def a137472540672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,2),false)}

def a137472638976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,2),false)}

def a137474605056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,2),false)}

def a138009378816 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,2),false)}

def a171832246272 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false),((4,2),false)}

theorem r177 : RobS (insert first (PHP 5 4)) 3 (↑a137472507904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137472507904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472507904 a137472507906 (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472507904 a137472507906 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137472507904 a137472507912 ((0,1),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a137472507904 a137472507936 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507936 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137472507904 a137472508032 ((0,3),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a137472507904 a137472508416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508416 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_41023 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137472507904 a137472509952 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137472507912 a137472509952 (by decide +kernel) (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a137472507904 a137472516096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516096 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137472507904 a137472540672 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137472508032 a137472540672 (by decide +kernel) (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137472507904 a137472638976 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638976 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137472507904 a137473032192 ((2,1),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a137472507904 a137474605056 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605056 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137472507904 a137480896512 ((2,3),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a137472507904 a137472507904 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507904 a137606725632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137472507904 a138009378816 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a138009378816) (by decide +kernel) (transport p5_34012 p4_2013 a522 a138009378816 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137472507904 a139619991552 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991552 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137472507904 a146062442496 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757706752 a146062442496 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a137472507904 a171832246272 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171832246272) (by decide +kernel) (transport p5_43012 p4_1203 a8202 a171832246272 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a137472507904 a137472507904 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507904 a687228321792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321792 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a131586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false)}

def a134742016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false)}

def a134742018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false)}

def a134742024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false)}

def a134742048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false)}

def a134742144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false)}

def a134742528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,1),false)}

def a134744064 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,1),false)}

def a134750208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,1),false)}

def a134774784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,1),false)}

def a671612928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false)}

def a8724676608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,0),false)}

def a34494480384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,1),false)}

def a34494482598 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494522888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

theorem r178 : RobS (insert first (PHP 5 4)) 3 (↑a134742016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134742016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134742016 a134742018 (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134742016 a134742018 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134742024 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134742048 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742048 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134742144 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134742528 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742528 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134744064 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134744064 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134750208 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134750208 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134774784 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774784 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134742016 a134873088 ((2,0),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a134742016 a134742016 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134742016 a136839168 ((2,2),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a134742016 a143130624 ((2,3),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a134742016 a168296448 ((3,0),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a134742016 a134742016 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134742016 a671612928 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a671612928) (by decide +kernel) (transport p5_32014 p4_1203 a522 a671612928 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a134742016 a2282225664 ((3,3),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a134742016 a8724676608 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676608 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a134742016 a34494480384 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494480384) (by decide +kernel) (transport p5_23401 p4_1023 a131586 a34494480384 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a134742016 a137573695488 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a134742016 a549890555904 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

def a524802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false)}

def a2148007936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false)}

def a2148007944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false)}

def a2148007968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false)}

def a2148008064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false)}

def a2148008448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false)}

def a2148009984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false)}

def a2148016128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false)}

def a2148040704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false)}

def a2148139008 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false)}

def a2150105088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false)}

def a2684878848 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false)}

def a36507746304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,1),false)}

theorem r179 : RobS (insert first (PHP 5 4)) 3 (↑a2148007936 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2148007936 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007936 a2148007938 (by decide +kernel) r122)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007936 a2148007938 ((0,0),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a2148007936 a2148007944 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148007968 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549757911048 a2148007968 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2148007936 a2148008064 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148008448 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2148007938 a2148008448 (by decide +kernel) (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a2148007936 a2148009984 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009984 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31024 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148016128 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a549757911048 a2148016128 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2148007936 a2148040704 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040704 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148139008 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2148007936 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007936 a2150105088 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2156396544 ((2,3),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a2148007936 a2181562368 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2148007936 a2282225664 ((3,1),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a2148007936 a2684878848 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a2684878848) (by decide +kernel) (transport p5_32014 p4_2310 a8202 a2684878848 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2148007936 a2148007936 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007936 a10737942528 ((4,0),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a2148007936 a36507746304 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507746304) (by decide +kernel) (transport p5_24301 p4_1302 a524802 a36507746304 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2148007936 a139586961408 ((4,2),false) (by decide +kernel) (by decide +kernel) r82)
  · exact Or.inl (branch_weaken a2148007936 a551903821824 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a34078720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false)}

def a34078722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false)}

def a34078728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false)}

def a34078752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false)}

def a34079232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false)}

def a34080768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false)}

def a34086912 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false)}

def a34111488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false)}

def a36175872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false)}

def a42467328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false)}

def a570949632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false)}

def a34393817088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false)}

theorem r180 : RobS (insert first (PHP 5 4)) 3 (↑a34078720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34078720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34078720 a34078722 (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r166))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34078720 a34078722 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a34078720 a34078728 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34078720 a34078752 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8592031752 a34078752 (by decide +kernel) (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a34078720 a34078848 ((0,3),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a34078720 a34079232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34079232 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a34078720 a34080768 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34080768 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31024 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34078720 a34086912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8592031752 a34086912 (by decide +kernel) (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a34078720 a34111488 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34078848 a34111488 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a34078720 a34209792 ((2,0),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a34078720 a34078720 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078720 a36175872 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a34078720 a42467328 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a34078720 a34078720 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078720 a168296448 ((3,1),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a34078720 a570949632 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a570949632) (by decide +kernel) (transport p5_32014 p4_0213 a8202 a570949632 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a34078720 a2181562368 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34078720 a8624013312 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a34078720 a34393817088 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393817088) (by decide +kernel) (transport p5_24301 p4_1023 a524802 a34393817088 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a34078720 a137473032192 ((4,2),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a34078720 a549789892608 ((4,3),false) (by decide +kernel) (by decide +kernel) r81)

def a2621440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false)}

def a2621442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false)}

def a2621472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false)}

def a2621568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false)}

def a2621952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false)}

def a2623488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false)}

def a2629632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false)}

def a2654208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false)}

def a539492352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false)}

def a8592556032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,0),false)}

def a34362359808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,1),false)}

def a137441574912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,2),false)}

def a549758435328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,3),false)}

theorem r181 : RobS (insert first (PHP 5 4)) 3 (↑a2621440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2621440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621440 a2621442 (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r166))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621440 a2621442 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a2621440 a2621448 ((0,1),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a2621440 a2621472 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2621448 a2621472 (by decide +kernel) (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2621440 a2621568 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a2621952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621952 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a2621440 a2623488 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2621448 a2623488 (by decide +kernel) (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2621440 a2629632 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2621448 a2629632 (by decide +kernel) (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2621440 a2654208 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654208 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a551910277248 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2621440 a2621440 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621440 a2621440 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621440 a8634565122 ((2,3),false) (by decide +kernel) (by decide +kernel) r166)
  · exact Or.inl (branch_weaken a2621440 a36175872 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a2621440 a136839168 ((3,1),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a2621440 a539492352 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a539492352) (by decide +kernel) (transport p5_23014 p4_2103 a522 a539492352 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2621440 a2150105088 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a8592556032 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a2621440 a34362359808 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34362359808) (by decide +kernel) (transport p5_24013 p4_1203 a522 a34362359808 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2621440 a137441574912 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a136839168 a137441574912 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a2621440 a549758435328 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8912896 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false)}

def a8912898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false)}

def a8912928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false)}

def a8913408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false)}

def a8914944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false)}

def a8921088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false)}

def a8945664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false)}

def a545783808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false)}

def a8598847488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,0),false)}

def a34368651264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,1),false)}

def a137447866368 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,2),false)}

def a137985925152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

theorem r182 : RobS (insert first (PHP 5 4)) 3 (↑a8912896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8912896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8912896 a8912898 (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r166))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8912896 a8912898 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8912896 a8912904 ((0,1),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a8912896 a8912928 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912928 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8912896 a8913024 ((0,3),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a8912896 a8913408 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913408 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8912896 a8914944 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8912904 a8914944 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a8912896 a8921088 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921088 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_21034 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8912896 a8945664 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8913024 a8945664 (by decide +kernel) (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a8912896 a137985925152 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a8912896 a8912896 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912896 a8634565122 ((2,2),false) (by decide +kernel) (by decide +kernel) r166)
  · exact Or.inl (branch_weaken a8912896 a8912896 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912896 a42467328 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8912896 a143130624 ((3,1),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a8912896 a545783808 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a545783808) (by decide +kernel) (transport p5_23014 p4_1320 a8202 a545783808 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8912896 a2156396544 ((3,3),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a8912896 a8598847488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847488 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a8912896 a34368651264 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368651264) (by decide +kernel) (transport p5_24013 p4_1302 a522 a34368651264 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8912896 a137447866368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866368 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8912896 a549764726784 ((4,3),false) (by decide +kernel) (by decide +kernel) r75)

def a655360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false)}

def a655392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false)}

def a655488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false)}

def a655872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false)}

def a657408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false)}

def a663552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false)}

def a688128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false)}

def a537526272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false)}

def a34360393728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,1),false)}

def a137439608832 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,2),false)}

def a549756469248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,3),false)}

theorem r183 : RobS (insert first (PHP 5 4)) 3 (↑a655360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a655360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655360 a655362 (by decide +kernel) r125)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655360 a655362 ((0,0),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a655360 a655368 ((0,1),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a655360 a655392 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655392 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a655488 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655488 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a655872 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a655362 a655872 (by decide +kernel) (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a655360 a657408 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a655368 a657408 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a655360 a663552 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663552 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_21034 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a688128 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688128 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a655360 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655360 a655360 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655360 a551910277248 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a655360 a137985925152 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a655360 a34209792 ((3,0),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a655360 a134873088 ((3,1),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a655360 a537526272 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a537526272) (by decide +kernel) (transport p5_23014 p4_0123 a8202 a537526272 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a655360 a2148139008 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139008 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a8590589952 ((4,0),false) (by decide +kernel) (by decide +kernel) r76)
  · exact Or.inl (branch_weaken a655360 a34360393728 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34360393728) (by decide +kernel) (transport p5_24013 p4_1023 a522 a34360393728 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a655360 a137439608832 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a655360 a549756469248 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8519680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false)}

def a8519688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false)}

def a8519712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false)}

def a8520192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false)}

def a8521728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false)}

def a8527872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false)}

def a8552448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false)}

def a142737408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false)}

def a545390592 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false)}

def a8598454272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,0),false)}

def a34368258048 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,1),false)}

def a34504837128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137447473152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,2),false)}

def a549764333568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,3),false)}

theorem r184 : RobS (insert first (PHP 5 4)) 3 (↑a8519680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8519680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519680 a8519682 (by decide +kernel) r127)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519680 a8519682 ((0,0),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a8519680 a8519688 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519688 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a8519712 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519712 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a8519808 ((0,3),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a8519680 a8520192 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8519682 a8520192 (by decide +kernel) (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a8519680 a8521728 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521728 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21043 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a8527872 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527872 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_21034 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a8552448 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8519808 a8552448 (by decide +kernel) (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a8519680 a8519680 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519680 a137985925152 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a8519680 a34504837128 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a8519680 a8519680 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519680 a42074112 ((3,0),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a8519680 a142737408 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a545390592 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a545390592) (by decide +kernel) (transport p5_23014 p4_0321 a8202 a545390592 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8519680 a2156003328 ((3,3),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a8519680 a8598454272 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a42074112 a8598454272 (by decide +kernel) (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a8519680 a34368258048 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368258048) (by decide +kernel) (transport p5_24013 p4_0312 a8202 a34368258048 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8519680 a137447473152 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473152 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8519680 a549764333568 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2156003328 a549764333568 (by decide +kernel) (by decide +kernel) r77))

def a137439477760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,2),false)}

def a137439477768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,2),false)}

def a137439477792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,2),false)}

def a137439478272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,2),false)}

def a137439479808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,2),false)}

def a137439485952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,2),false)}

def a137439510528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,2),false)}

def a137976348672 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,2),false)}

def a146029412352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,2),false)}

def a171799216128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false),((4,2),false)}

def a687195291648 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,2),false),((4,3),false)}

theorem r185 : RobS (insert first (PHP 5 4)) 3 (↑a137439477760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137439477760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477760 a137439477762 (by decide +kernel) r135)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477760 a137439477762 ((0,0),false) (by decide +kernel) (by decide +kernel) r135)
  · exact Or.inl (branch_weaken a137439477760 a137439477768 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137439477760 a137439477792 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477792 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439477760 a137439477888 ((0,3),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a137439477760 a137439478272 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439477762 a137439478272 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a137439477760 a137439479808 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479808 a713099315208 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137439477760 a137439485952 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439485952 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_21034 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439477760 a137439510528 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439477888 a137439510528 (by decide +kernel) (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a137439477760 a137439608832 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608832 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439477760 a137439477760 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477760 a137441574912 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a136839168 a137441574912 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a137439477760 a137447866368 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866368 a137985925152 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137985925152) (by decide +kernel) (transport p5_20134 p4_0132 a551911719018 a137985925152 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137439477760 a137473032192 ((3,0),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a137439477760 a137573695488 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137439477760 a137976348672 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137976348672) (by decide +kernel) (transport p5_34201 p4_2103 a524802 a137976348672 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a137439477760 a139586961408 ((3,3),false) (by decide +kernel) (by decide +kernel) r82)
  · exact Or.inl (branch_weaken a137439477760 a146029412352 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412352 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137439477760 a171799216128 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171799216128) (by decide +kernel) (transport p5_42013 p4_1203 a522 a171799216128 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137439477760 a137439477760 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477760 a687195291648 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

def a142606336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false)}

def a142606344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false)}

def a142606368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false)}

def a142606464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false)}

def a142606848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false)}

def a142608384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false)}

def a142614528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false)}

def a142639104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false)}

def a144703488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false)}

def a679477248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false)}

def a8732540928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false)}

def a34502344704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,1),false)}

theorem r186 : RobS (insert first (PHP 5 4)) 3 (↑a142606336 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a142606336 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142606336 a142606338 (by decide +kernel) r137)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142606336 a142606338 ((0,0),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a142606336 a142606344 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606368 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137447342088 a142606368 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a142606336 a142606464 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606848 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a142606338 a142606848 (by decide +kernel) (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a142606336 a142608384 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608384 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21043 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142614528 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a137447342088 a142614528 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a142606336 a142639104 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639104 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142737408 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a143130624 ((2,1),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a142606336 a144703488 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703488 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606336 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606336 a176160768 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606336 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606336 a679477248 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a679477248) (by decide +kernel) (transport p5_32014 p4_1230 a8202 a679477248 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a142606336 a2290089984 ((3,3),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a142606336 a8732540928 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137480896512 a8732540928 (by decide +kernel) (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a142606336 a34502344704 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34502344704) (by decide +kernel) (transport p5_34201 p4_1302 a524802 a34502344704 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a142606336 a137581559808 ((4,2),false) (by decide +kernel) (by decide +kernel) r79)
  · exact Or.inl (branch_weaken a142606336 a549898420224 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420224 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a134348800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false)}

def a134348802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false)}

def a134348808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false)}

def a134348832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false)}

def a134349312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false)}

def a134350848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false)}

def a134356992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false)}

def a134381568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false)}

def a136445952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false)}

def a671219712 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false)}

def a8724283392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false)}

def a34494087168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false)}

theorem r187 : RobS (insert first (PHP 5 4)) 3 (↑a134348800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134348800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348800 a134348802 (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348800 a134348802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134348808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134348832 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137439084552 a134348832 (by decide +kernel) (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a134348800 a134348928 ((0,3),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a134348800 a134349312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349312 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_31024 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134350848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350848 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_21043 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a134356992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a137439084552 a134356992 (by decide +kernel) (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a134348800 a134381568 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134348928 a134381568 (by decide +kernel) (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a134348800 a134348800 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348800 a134873088 ((2,1),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a134348800 a136445952 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445952 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a142737408 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20143 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a167903232 ((3,0),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a134348800 a134348800 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348800 a671219712 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a671219712) (by decide +kernel) (transport p5_32014 p4_1203 a8202 a671219712 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a134348800 a2281832448 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a8724283392 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283392 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134348800 a34494087168 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494087168) (by decide +kernel) (transport p5_34201 p4_1023 a524802 a34494087168 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134348800 a137573302272 ((4,2),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a134348800 a549890162688 ((4,3),false) (by decide +kernel) (by decide +kernel) r83)

def a2155872256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false)}

def a2155872258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,3),false)}

def a2155872264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,3),false)}

def a2155872288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,3),false)}

def a2155872384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,3),false)}

def a2155872768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,3),false)}

def a2155874304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,3),false)}

def a2155880448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,3),false)}

def a2155905024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,3),false)}

def a2157969408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false)}

def a2692743168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false)}

def a10745806848 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,0),false)}

def a36515610624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,1),false)}

def a139594825728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,2),false)}

def a457422438528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r188 : RobS (insert first (PHP 5 4)) 3 (↑a2155872256 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2155872256 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2155872256 a2155872258 (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2155872256 a2155872258 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2155872256 a2155872264 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2155872256 a2155872288 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872288 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2155872256 a2155872384 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a2155872256 a2155872768 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872768 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a2155872256 a2155874304 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155874304 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a2155872256 a2155880448 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880448 a551911713408 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a2155872256 a2155905024 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155905024 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a2155872256 a2156003328 ((2,0),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a2155872256 a2156396544 ((2,1),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a2155872256 a2157969408 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549764726784 a2157969408 (by decide +kernel) (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a2155872256 a2155872256 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2155872256 a2189426688 ((3,0),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a2155872256 a2290089984 ((3,1),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a2155872256 a2692743168 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a2692743168) (by decide +kernel) (transport p5_32014 p4_3201 a522 a2692743168 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2155872256 a2155872256 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2155872256 a10745806848 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2155872256 a36515610624 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36515610624) (by decide +kernel) (transport p5_23401 p4_3102 a524802 a36515610624 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2155872256 a139594825728 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0213 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2155872256 a551911686144 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911686144 a551911719018 (by decide +kernel) r167))

def a41943040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false)}

def a41943042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false)}

def a41943072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false)}

def a41943168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false)}

def a41943552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,0),false)}

def a41945088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,0),false)}

def a41951232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,0),false)}

def a41975808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,0),false)}

def a44040192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false)}

def a578813952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false)}

def a34401681408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false)}

theorem r189 : RobS (insert first (PHP 5 4)) 3 (↑a41943040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a41943040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41943040 a41943042 (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r166))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41943040 a41943042 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a41943040 a41943048 ((0,1),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a41943040 a41943072 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8598323208 a41943072 (by decide +kernel) (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a41943040 a41943168 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a41943552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943552 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a41943040 a41945088 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a41943048 a41945088 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a41943040 a41951232 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8598323208 a41951232 (by decide +kernel) (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a41943040 a41975808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975808 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a42074112 ((2,0),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a41943040 a42467328 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a41943040 a44040192 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040192 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a41943040 a41943040 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943040 a41943040 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943040 a176160768 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a578813952 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a578813952) (by decide +kernel) (transport p5_32014 p4_0231 a8202 a578813952 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a41943040 a2189426688 ((3,3),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a41943040 a8631877632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a41943040 a34401681408 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34401681408) (by decide +kernel) (transport p5_34201 p4_0132 a2099202 a34401681408 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a41943040 a137480896512 ((4,2),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a41943040 a549797756928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a549756338176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,3),false)}

def a549756338184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,3),false)}

def a549756338208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,3),false)}

def a549756338304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,3),false)}

def a549756338688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,3),false)}

def a549756340224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,3),false)}

def a549756346368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,3),false)}

def a549756370944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,3),false)}

def a550293209088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,3),false)}

def a558346272768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,3),false)}

def a584116076544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false),((4,3),false)}

theorem r190 : RobS (insert first (PHP 5 4)) 3 (↑a549756338176 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549756338176 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338176 a549756338178 (by decide +kernel) r141)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338176 a549756338178 ((0,0),false) (by decide +kernel) (by decide +kernel) r141)
  · exact Or.inl (branch_weaken a549756338176 a549756338184 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549756338176 a549756338208 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2149580808 a549756338208 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a549756338176 a549756338304 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756338688 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549756338178 a549756338688 (by decide +kernel) (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a549756338176 a549756340224 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340224 a713099315208 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549756338176 a549756346368 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2149580808 a549756346368 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a549756338176 a549756370944 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370944 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756469248 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469248 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549756338176 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338176 a549758435328 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a549764726784 ((2,3),false) (by decide +kernel) (by decide +kernel) r75)
  · exact Or.inl (branch_weaken a549756338176 a549789892608 ((3,0),false) (by decide +kernel) (by decide +kernel) r81)
  · exact Or.inl (branch_weaken a549756338176 a549890555904 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549756338176 a550293209088 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a550293209088) (by decide +kernel) (transport p5_23401 p4_1230 a2099202 a550293209088 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a549756338176 a551903821824 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549756338176 a558346272768 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549756338176 a584116076544 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584116076544) (by decide +kernel) (transport p5_42013 p4_1302 a522 a584116076544 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549756338176 a687195291648 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549756338176 a549756338176 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a33685504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false)}

def a33685506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false)}

def a33685512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false)}

def a33685536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false)}

def a33685632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false)}

def a33686016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false)}

def a33687552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false)}

def a33693696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false)}

def a33718272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false)}

def a35782656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false)}

def a570556416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false)}

def a34393423872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,1),false)}

theorem r191 : RobS (insert first (PHP 5 4)) 3 (↑a33685504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33685504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33685504 a33685506 (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33685504 a33685506 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33685504 a33685512 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33685504 a33685536 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685536 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33685504 a33685632 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33685504 a33686016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33686016 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33685504 a33687552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33687552 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33685504 a33693696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693696 a8623663362 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33685504 a33718272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718272 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a33685504 a33685504 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33685504 a34209792 ((2,1),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a33685504 a35782656 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8590589952 a35782656 (by decide +kernel) (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a33685504 a42074112 ((2,3),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a33685504 a33685504 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33685504 a167903232 ((3,1),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a33685504 a570556416 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a570556416) (by decide +kernel) (transport p5_32014 p4_0213 a522 a570556416 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a33685504 a2181169152 ((3,3),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a33685504 a8623620096 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a33685504 a34393423872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393423872) (by decide +kernel) (transport p5_23401 p4_0123 a524802 a34393423872 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33685504 a137472638976 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638976 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33685504 a549789499392 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r191

end RUPResearch.KernelDominance8
