import KernelDominance7Node16

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137472507912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,2),false)}

def a137472508424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((4,2),false)}

def a137472509960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((4,2),false)}

def a137472516104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false)}

def a137472638984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((4,2),false)}

def a137474605064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,2),false)}

def a171832246280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false),((4,2),false)}

theorem r272 : RobS (insert first (PHP 5 4)) 2 (↑a137472507912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137472507912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472507912 a137472507914 (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472507912 a137472507914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a137472507944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507944 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137472507912 a137472508040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508040 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472507912 a137472508424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508424 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137472507912 a137472509960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472509960 a174584236040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34012 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a137472516104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516104 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472507912 a137472540680 ((1,3),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a137472507912 a137472638984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638984 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137472507912 a137473032200 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032200 a174584236040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34012 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a137474605064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605064 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472507912 a137480896520 ((2,3),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a137606725640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725640 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a138009378824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378824 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472507912 a139619991560 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991560 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a146062442504 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442504 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137472507912 a171832246280 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171832246280) (by decide +kernel) (transport p5_40312 p4_1203 a2097674 a171832246280 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a687228321800 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321800 a725883159050 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159050) (by decide +kernel) (transport p5_40123 p4_1230 a551911719530 a725883159050 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a9126805512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false)}

def a9126806024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false),((4,0),false)}

def a9126807560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false),((4,0),false)}

def a9126813704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((4,0),false)}

def a9126936584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,0),false)}

def a9128902664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,0),false)}

def a43486543880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,1),false)}

theorem r273 : RobS (insert first (PHP 5 4)) 2 (↑a9126805512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9126805512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9126805512 a9126805514 (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) r105))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9126805512 a9126805514 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a9126805544 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805544 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9126805512 a9126805640 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805640 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805512 a9126806024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126806024 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9126805512 a9126807560 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807560 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9126813704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813704 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805512 a9126838280 ((1,3),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a9126805512 a9126936584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936584 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9126805512 a9127329800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329800 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9128902664 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902664 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805512 a9135194120 ((2,3),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a9126805512 a9160359944 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359944 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9126805512 a9261023240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023240 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a11274289160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289160 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a43486543880 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43486543880) (by decide +kernel) (transport p5_40312 p4_1023 a2097674 a43486543880 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a9126805512 a146565758984 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565758984 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805512 a558882619400 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619400 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137573171202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false)}

def a137573171714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false),((4,2),false)}

def a137573173250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,2),false)}

def a137573179394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,2),false)}

def a137573695490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575268354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a171932909570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false),((4,2),false)}

theorem r274 : RobS (insert first (PHP 5 4)) 2 (↑a137573171202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573171202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171202 a137573171210 (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a137573171210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171202 a137573171234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171234 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137573171330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171202 a137573171714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171714 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a137573171202 a137573173250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173250 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137573179394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179394 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171202 a137573203970 ((1,3),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a137573171202 a137573302274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a137573171202 a137573695490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695490 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137575268354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268354 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171202 a137581559810 ((2,3),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a137573171202 a137606725634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725634 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a138110042114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042114 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171202 a139720654850 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654850 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a146163105794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105794 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a137573171202 a171932909570 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171932909570) (by decide +kernel) (transport p5_43012 p4_1203 a2097674 a171932909570 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a687328985090 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985090 a713099315210 (by decide +kernel) r112))

def a537395714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false)}

def a545259528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false)}

def a545259530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,2),false)}

def a545259656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,2),false)}

def a545260040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((3,2),false)}

def a545261576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,2),false)}

def a545267720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,2),false)}

def a545292296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,2),false)}

def a545390600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,2),false)}

def a545783816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,2),false)}

def a578813960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,2),false)}

def a34904997896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a137984213000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,2),false)}

theorem r275 : RobS (insert first (PHP 5 4)) 2 (↑a545259528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a545259528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545259528 a545259530 (by decide +kernel) (cube_mono a545259530 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545259528 a545259530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259530 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a545259528 a545259528 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259528 a545259560 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259560 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a545259528 a545259656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259656 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a545259528 a545260040 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a545261570 a545260040 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a545259528 a545261576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545261576 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a545259528 a545267720 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267720 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a545259528 a545292296 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292296 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a545259528 a545390600 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390600 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a545259528 a545783816 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783816 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a545259528 a547356680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356680 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a545259528 a545259528 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259528 a578813960 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813960 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a545259528 a679477256 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477256 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a545259528 a545259528 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259528 a37052481544 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481544 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a545259528 a9135194120 ((4,0),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a545259528 a34904997896 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34904997896) (by decide +kernel) (transport p5_04321 p4_1230 a537395714 a34904997896 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a545259528 a137984213000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984213000 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a545259528 a550301073416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073416 a586808328298 (by decide +kernel) r96))

def a41943048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false)}

def a41943080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,0),false)}

def a41943176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,0),false)}

def a41943560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((3,0),false)}

def a41945096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,0),false)}

def a41975816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,0),false)}

def a42467336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,0),false)}

def a44040200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,0),false)}

def a8631877640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,0),false)}

def a34401681416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,1),false)}

theorem r276 : RobS (insert first (PHP 5 4)) 2 (↑a41943048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a41943048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41943048 a41943050 (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41943048 a41943050 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a41943048 a41943048 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a41943080 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943080 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a41943048 a41943176 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943176 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a41943048 a41943560 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943560 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a41943048 a41945096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a41945096 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943048 a41951240 ((1,2),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a41943048 a41975816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975816 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a41943048 a42074120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074120 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a41943048 a42467336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467336 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a41943048 a44040200 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040200 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a41943048 a41943048 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a41943048 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a176160776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160776 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943048 a578813960 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813960 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943048 a2189426696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426696 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a41943048 a8631877640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877640 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a41943048 a34401681416 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34401681416) (by decide +kernel) (transport p5_04321 p4_1032 a537395714 a34401681416 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a41943048 a137480896520 ((4,2),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a41943048 a549797756936 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756936 a551945273450 (by decide +kernel) r95))

def a8912904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false)}

def a8912906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((2,3),false)}

def a8912936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,3),false)}

def a8913416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false),((2,3),false)}

def a8914952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,3),false)}

def a8921096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,3),false)}

def a8945672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,3),false)}

def a8598847496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,0),false)}

def a34368651272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,1),false)}

def a137447866376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,2),false)}

theorem r277 : RobS (insert first (PHP 5 4)) 2 (↑a8912904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8912904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8912904 a8912906 (by decide +kernel) (cube_mono a8912906 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8912904 a8912906 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912906 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a8912904 a8912904 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912904 a8912936 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912936 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a8912904 a8913032 ((0,3),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a8912904 a8913416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913416 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8912904 a8914952 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8914952 a37153671176 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37153671176) (by decide +kernel) (transport p5_32014 p4_3021 a551911719530 a37153671176 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8912904 a8921096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921096 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8912904 a8945672 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945672 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a8912904 a137985925160 ((2,0),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a8912904 a8912904 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912904 a8634565130 ((2,2),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a8912904 a8912904 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912904 a42467336 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467336 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a8912904 a143130632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130632 a34502911496 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502911496) (by decide +kernel) (transport p5_12034 p4_3021 a551911719530 a34502911496 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8912904 a545783816 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783816 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a8912904 a2156396552 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396552 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a8912904 a8598847496 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847496 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a8912904 a34368651272 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368651272) (by decide +kernel) (transport p5_20413 p4_1302 a131594 a34368651272 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a8912904 a137447866376 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866376 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a8912904 a549764726792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726792 a551912243306 (by decide +kernel) r124))

def a2621448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false)}

def a2621450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((2,2),false)}

def a2621576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,2),false)}

def a2621960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false),((2,2),false)}

def a2623496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false)}

def a2629640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,2),false)}

def a2654216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,2),false)}

def a36175880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,0),false)}

def a2150105096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,3),false)}

def a8592556040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,0),false)}

def a34362359816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,1),false)}

def a549758435336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,3),false)}

theorem r278 : RobS (insert first (PHP 5 4)) 2 (↑a2621448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2621448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621448 a2621450 (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) r125))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621448 a2621450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a2621448 a2621448 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a2621480 ((0,2),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a2621448 a2621576 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621576 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a2621448 a2621960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621960 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a2623496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623496 a37147379720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37147379720) (by decide +kernel) (transport p5_32014 p4_2031 a551911719530 a37147379720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a2629640 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2629640 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a2621448 a2654216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654216 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a551910277256 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2621448 a2621448 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a2621448 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a8634565130 ((2,3),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a2621448 a36175880 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175880 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a2621448 a136839176 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839176 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12034 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a539492360 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492360 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a2621448 a2150105096 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105096 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a8592556040 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556040 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a2621448 a34362359816 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34362359816) (by decide +kernel) (transport p5_20413 p4_1203 a131594 a34362359816 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2621448 a137441574920 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574920 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a2621448 a549758435336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435336 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a655368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false)}

def a655400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((2,1),false)}

def a655496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((2,1),false)}

def a655880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((2,1),false)}

def a657416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false)}

def a663560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,1),false)}

def a688136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,1),false)}

def a537526280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,2),false)}

def a2148139016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,3),false)}

def a34360393736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,1),false)}

def a137439608840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,2),false)}

def a549756469256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,3),false)}

theorem r279 : RobS (insert first (PHP 5 4)) 2 (↑a655368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a655368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655368 a655370 (by decide +kernel) r23)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655368 a655370 ((0,0),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a655368 a655368 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a655400 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655400 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a655368 a655496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655496 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a655368 a655880 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655880 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a657416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a657416 a37145413640 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145413640) (by decide +kernel) (transport p5_32014 p4_0231 a551911719530 a37145413640 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a663560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663560 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a688136 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688136 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a655368 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a655368 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a551910277256 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655368 a137985925160 ((2,3),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a655368 a34209800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209800 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a655368 a134873096 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873096 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12034 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a537526280 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526280 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a655368 a2148139016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139016 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a8590589960 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589960 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a655368 a34360393736 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360393736) (by decide +kernel) (transport p5_20413 p4_1023 a131594 a34360393736 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a655368 a137439608840 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608840 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a655368 a549756469256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469256 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2149580808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false)}

def a2149580810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,3),false)}

def a2149580840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,3),false)}

def a2149581320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,3),false)}

def a2149582856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149589000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false)}

def a2149613576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,3),false)}

def a2149711880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false)}

def a2183135240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false)}

def a36509319176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a551905394696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,3),false)}

theorem r280 : RobS (insert first (PHP 5 4)) 2 (↑a2149580808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2149580808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149580808 a2149580810 (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149580808 a2149580810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a2149580840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580840 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2149580808 a2149580936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580936 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2149580808 a2149581320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2149582850 a2149581320 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a2149580808 a2149582856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149582856 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149589000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2149580808 a2149613576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613576 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2149580808 a2149711880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711880 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2150105096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105096 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a2157969416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969416 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2149580808 a2183135240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2283798536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798536 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2686451720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451720 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a10739515400 ((4,0),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a2149580808 a36509319176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36509319176) (by decide +kernel) (transport p5_04231 p4_1230 a537395714 a36509319176 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2149580808 a139588534280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534280 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2149580808 a551905394696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394696 a551913816170 (by decide +kernel) r121))

def a2147614728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false)}

def a2147614730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,3),false)}

def a2147614760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,3),false)}

def a2147615240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,3),false)}

def a2147616776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,3),false)}

def a2147647496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,3),false)}

def a2684485640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false)}

def a36507353096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,1),false)}

def a551903428616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,3),false)}

theorem r281 : RobS (insert first (PHP 5 4)) 2 (↑a2147614728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147614728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614728 a2147614730 (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r127))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614728 a2147614730 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a2147614760 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614760 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2147614728 a2147614856 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614856 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147614728 a2147615240 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615240 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147614728 a2147616776 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147616776 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2147622920 ((1,2),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a2147614728 a2147647496 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647496 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a2148139016 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139016 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2149711880 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711880 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2156003336 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003336 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2147614728 a2181169160 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169160 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147614728 a2281832456 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832456 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a2147614728 a2684485640 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485640 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a10737549320 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549320 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147614728 a36507353096 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507353096) (by decide +kernel) (transport p5_04231 p4_1032 a537395714 a36507353096 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147614728 a139586568200 ((4,2),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a2147614728 a551903428616 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428616 a551911850090 (by decide +kernel) r127))

def a35651592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false)}

def a35651624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,0),false)}

def a35651720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,0),false)}

def a35652104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,0),false)}

def a35653640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,0),false)}

def a35659784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false)}

def a8625586184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,0),false)}

def a34395389960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,1),false)}

theorem r282 : RobS (insert first (PHP 5 4)) 2 (↑a35651592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35651592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35651592 a35651594 (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35651592 a35651594 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a35651624 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651624 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35651592 a35651720 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651720 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651592 a35652104 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35652104 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35651592 a35653640 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653640 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a35659784 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651592 a35684360 ((1,3),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a35651592 a35782664 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782664 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35651592 a36175880 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175880 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a44040200 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040200 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a169869320 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869320 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a572522504 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522504 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651592 a2183135240 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a8625586184 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586184 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35651592 a34395389960 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34395389960) (by decide +kernel) (transport p5_04321 p4_1023 a537395714 a34395389960 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a35651592 a137474605064 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605064 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651592 a549791465480 ((4,3),false) (by decide +kernel) (by decide +kernel) r31)

def a537001992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false)}

def a537001994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,2),false)}

def a537002120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,2),false)}

def a537002504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,2),false)}

def a537004040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,2),false)}

def a537010184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,2),false)}

def a34896740360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,1),false)}

def a137975955464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,2),false)}

theorem r283 : RobS (insert first (PHP 5 4)) 2 (↑a537001992 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a537001992 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537001992 a537001994 (by decide +kernel) (cube_mono a537001994 a137978060954 (by decide +kernel) r128))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537001992 a537001994 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001994 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537001992 a537001992 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001992 a537002024 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002024 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a537001992 a537002120 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002120 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537001992 a537002504 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002504 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a537001992 a537004040 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537004040 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537001992 a537010184 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537010184 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537001992 a537034760 ((1,3),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a537001992 a537001992 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001992 a537526280 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526280 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a537001992 a539099144 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099144 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537001992 a545390600 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390600 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a537001992 a570556424 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556424 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a537001992 a671219720 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219720 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a537001992 a537001992 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001992 a2684485640 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485640 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a537001992 a9126936584 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936584 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a537001992 a34896740360 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896740360) (by decide +kernel) (transport p5_04231 p4_1023 a537395714 a34896740360 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a537001992 a137975955464 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955464 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537001992 a550292815880 ((4,3),false) (by decide +kernel) (by decide +kernel) r32)

def a537395328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false)}

def a537395330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,2),false)}

def a537395336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,2),false)}

def a537395840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,2),false)}

def a537397376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,2),false)}

def a537403520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,2),false)}

def a537428096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,2),false)}

def a537526400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,2),false)}

def a545783936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,2),false)}

def a570949760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,2),false)}

def a34897133696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,1),false)}

def a137976348800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,2),false)}

theorem r284 : RobS (insert first (PHP 5 4)) 2 (↑a537395328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a537395328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537395328 a537395330 (by decide +kernel) (cube_mono a537395330 a137978454170 (by decide +kernel) r125))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537395328 a537395330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395330 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395328 a537395336 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395336 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395328 a537395360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395360 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395328 a537395328 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395328 a537395840 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537427970 a537395840 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a537395328 a537397376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397376 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395328 a537403520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537403520 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395328 a537428096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a537428096 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395328 a537526400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526400 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a537395328 a537395328 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395328 a539492480 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492480 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395328 a545783936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783936 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a537395328 a570949760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949760 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395328 a671613056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671613056 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395328 a537395328 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395328 a2684878976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878976 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395328 a9127329920 ((4,0),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a537395328 a34897133696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34897133696) (by decide +kernel) (transport p5_24301 p4_1230 a537395714 a34897133696 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a537395328 a137976348800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348800 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a537395328 a550293209216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209216 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34078848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false)}

def a34078856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,0),false)}

def a34078880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,0),false)}

def a34079360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,0),false)}

def a34080896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,0),false)}

def a34087040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,0),false)}

def a34111616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,0),false)}

def a36176000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,0),false)}

def a42467456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,0),false)}

def a8624013440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,0),false)}

def a34393817216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,1),false)}

theorem r285 : RobS (insert first (PHP 5 4)) 2 (↑a34078848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34078848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34078848 a34078850 (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34078848 a34078850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34078856 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078856 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34078848 a34078880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078880 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a34079360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34079360 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34078848 a34080896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34080896 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34087040 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34111520 a34087040 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a34078848 a34111616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111616 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34209920 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209920 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a36176000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36176000 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a34078848 a42467456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467456 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a168296576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296576 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a570949760 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949760 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a2181562496 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562496 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a8624013440 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013440 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34078848 a34393817216 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393817216) (by decide +kernel) (transport p5_24301 p4_1032 a537395714 a34393817216 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a34078848 a137473032320 ((4,2),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a34078848 a549789892736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892736 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a524424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false)}

def a524936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,1),false)}

def a526472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false)}

def a532616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,1),false)}

def a557192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,1),false)}

def a8590459016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,0),false)}

def a34360262792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,1),false)}

def a137439477896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,2),false)}

theorem r286 : RobS (insert first (PHP 5 4)) 2 (↑a524424 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524424 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524424 a137978454170 (by decide +kernel) r125)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524424 a137978454170 ((0,0),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a524424 a524424 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a8624145065 ((0,2),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a524424 a524424 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a524936 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524936 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a526472 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526472 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a532616 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532616 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a524424 a557192 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557192 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a655496 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655496 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a524424 a524424 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a2621576 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621576 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a524424 a8913032 ((2,3),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a524424 a34078856 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078856 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a524424 a134742152 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742152 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a537395336 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395336 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a524424 a2148008072 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008072 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a8590459016 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459016 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a524424 a34360262792 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360262792) (by decide +kernel) (transport p5_02413 p4_1302 a131594 a34360262792 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a524424 a137439477896 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477896 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a524424 a549756338312 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338312 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a524328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false)}

def a524840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,1),false)}

def a526376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false)}

def a532520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,1),false)}

def a557096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false)}

def a34078760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,0),false)}

def a2148007976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,3),false)}

def a8590458920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,0),false)}

def a34360262696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,1),false)}

def a549756338216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,3),false)}

theorem r287 : RobS (insert first (PHP 5 4)) 2 (↑a524328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524328 a551912243306 (by decide +kernel) r124)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524328 a551912243306 ((0,0),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a524328 a524328 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a524328 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a8624145065 ((0,3),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a524328 a524840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524840 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a526376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a532520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532520 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a557096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557096 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a524328 a655400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655400 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a524328 a524328 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a2621480 ((2,2),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a524328 a8912936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912936 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a524328 a34078760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078760 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a524328 a134742056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a537395240 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395240 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a524328 a2148007976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007976 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a524328 a8590458920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458920 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a524328 a34360262696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360262696) (by decide +kernel) (transport p5_02413 p4_1203 a131594 a34360262696 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a524328 a137439477800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477800 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a524328 a549756338216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338216 a551912243306 (by decide +kernel) r124))

#print axioms r287

end RUPResearch.KernelDominance7
