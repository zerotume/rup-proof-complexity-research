import KernelDominance6Node32

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a34393292800 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false)}

def a34393292802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,1),false)}

def a34393292808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false)}

def a34393293312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,1),false)}

def a34393294848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,1),false)}

def a34393300992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,1),false)}

def a34393325568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,1),false)}

def a34393423872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,1),false)}

def a34393817088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false)}

theorem r528 : RobS (insert first (PHP 5 4)) 3 (↑a34393292800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34393292800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34393292800 a34393292802 (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34393292800 a34393292802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292802 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34393292800 a34393292808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292808 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34393292800 a34393292832 ((0,2),false) (by decide +kernel) (by decide +kernel) r353)
  · exact Or.inl (branch_weaken a34393292800 a34393292928 ((0,3),false) (by decide +kernel) (by decide +kernel) r310)
  · exact Or.inl (branch_weaken a34393292800 a34393293312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393293312 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34393292800 a34393294848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393294848 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34393292800 a34393300992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34393292832 a34393300992 (by decide +kernel) (by decide +kernel) r353))
  · exact Or.inl (branch_weaken a34393292800 a34393325568 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34393292928 a34393325568 (by decide +kernel) (by decide +kernel) r310))
  · exact Or.inl (branch_weaken a34393292800 a34393423872 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393423872 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34393292800 a34393817088 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817088 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34393292800 a34395389952 ((2,2),false) (by decide +kernel) (by decide +kernel) r278)
  · exact Or.inl (branch_weaken a34393292800 a34401681408 ((2,3),false) (by decide +kernel) (by decide +kernel) r238)
  · exact Or.inl (branch_weaken a34393292800 a34393292800 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292800 a34527510528 ((3,1),false) (by decide +kernel) (by decide +kernel) r224)
  · exact Or.inl (branch_weaken a34393292800 a34930163712 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163712 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34393292800 a36540776448 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776448 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34393292800 a42983227392 ((4,0),false) (by decide +kernel) (by decide +kernel) r218)
  · exact Or.inl (branch_weaken a34393292800 a34393292800 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292800 a171832246272 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246272 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a34393292800 a584149106688 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106688 a725883159042 (by decide +kernel) r479))

def a549764202496 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,3),false)}

def a549764202498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,3),false)}

def a549764202504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,3),false)}

def a549764202528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,3),false)}

def a549764202624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,3),false)}

def a549764203008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,3),false)}

def a549764204544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,3),false)}

def a549764210688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,3),false)}

def a549764235264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,3),false)}

theorem r529 : RobS (insert first (PHP 5 4)) 3 (↑a549764202496 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549764202496 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549764202496 a549764202498 (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549764202496 a549764202498 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549764202496 a549764202504 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549764202496 a549764202528 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202528 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549764202496 a549764202624 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549764202496 a549764203008 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764203008 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549764202496 a549764204544 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204544 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549764202496 a549764210688 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210688 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a549764202496 a549764235264 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764235264 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549764202496 a549764333568 ((2,0),false) (by decide +kernel) (by decide +kernel) r246)
  · exact Or.inl (branch_weaken a549764202496 a549764726784 ((2,1),false) (by decide +kernel) (by decide +kernel) r244)
  · exact Or.inl (branch_weaken a549764202496 a549766299648 ((2,2),false) (by decide +kernel) (by decide +kernel) r242)
  · exact Or.inl (branch_weaken a549764202496 a549764202496 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764202496 a549797756928 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549764202496 a549898420224 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420224 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549764202496 a550301073408 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073408 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549764202496 a551911686144 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911686144 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a549764202496 a558354137088 ((4,0),false) (by decide +kernel) (by decide +kernel) r229)
  · exact Or.inl (branch_weaken a549764202496 a584123940864 ((4,1),false) (by decide +kernel) (by decide +kernel) r228)
  · exact Or.inl (branch_weaken a549764202496 a687203155968 ((4,2),false) (by decide +kernel) (by decide +kernel) r227)
  · exact Or.inl (branch_weaken a549764202496 a549764202496 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137447342080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,2),false)}

def a137447342112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,2),false)}

def a137447342208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,2),false)}

def a137447342592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,2),false)}

def a137447344128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,2),false)}

def a137447350272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,2),false)}

def a137447374848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,2),false)}

def a137447473152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,2),false)}

def a137447866368 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,2),false)}

theorem r530 : RobS (insert first (PHP 5 4)) 3 (↑a137447342080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137447342080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447342080 a137447342082 (by decide +kernel) r396)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447342080 a137447342082 ((0,0),false) (by decide +kernel) (by decide +kernel) r396)
  · exact Or.inl (branch_weaken a137447342080 a137447342088 ((0,1),false) (by decide +kernel) (by decide +kernel) r395)
  · exact Or.inl (branch_weaken a137447342080 a137447342112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342112 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137447342080 a137447342208 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342208 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a137447342592 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137447342082 a137447342592 (by decide +kernel) (by decide +kernel) r396))
  · exact Or.inl (branch_weaken a137447342080 a137447344128 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137447342088 a137447344128 (by decide +kernel) (by decide +kernel) r395))
  · exact Or.inl (branch_weaken a137447342080 a137447350272 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350272 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137447342080 a137447374848 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a137447473152 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473152 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137447342080 a137447866368 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866368 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137447342080 a137449439232 ((2,2),false) (by decide +kernel) (by decide +kernel) r243)
  · exact Or.inl (branch_weaken a137447342080 a137447342080 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342080 a137480896512 ((3,0),false) (by decide +kernel) (by decide +kernel) r236)
  · exact Or.inl (branch_weaken a137447342080 a137581559808 ((3,1),false) (by decide +kernel) (by decide +kernel) r235)
  · exact Or.inl (branch_weaken a137447342080 a137984212992 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212992 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137447342080 a139594825728 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a146037276672 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276672 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a171807080448 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080448 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137447342080 a137447342080 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342080 a687203155968 ((4,3),false) (by decide +kernel) (by decide +kernel) r227)

def a34368126976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,1),false)}

def a34368126984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,1),false)}

def a34368127104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,1),false)}

def a34368127488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,1),false)}

def a34368129024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,1),false)}

def a34368135168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,1),false)}

def a34368159744 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,1),false)}

def a34368258048 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,1),false)}

def a34370224128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,1),false)}

theorem r531 : RobS (insert first (PHP 5 4)) 3 (↑a34368126976 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34368126976 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34368126976 a34368126978 (by decide +kernel) r398)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34368126976 a34368126978 ((0,0),false) (by decide +kernel) (by decide +kernel) r398)
  · exact Or.inl (branch_weaken a34368126976 a34368126984 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368126984 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34368126976 a34368127008 ((0,2),false) (by decide +kernel) (by decide +kernel) r374)
  · exact Or.inl (branch_weaken a34368126976 a34368127104 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127104 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34368126976 a34368127488 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34368126978 a34368127488 (by decide +kernel) (by decide +kernel) r398))
  · exact Or.inl (branch_weaken a34368126976 a34368129024 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368129024 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34368126976 a34368135168 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34368127008 a34368135168 (by decide +kernel) (by decide +kernel) r374))
  · exact Or.inl (branch_weaken a34368126976 a34368159744 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368159744 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34368126976 a34368258048 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258048 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34368126976 a34368651264 ((2,1),false) (by decide +kernel) (by decide +kernel) r254)
  · exact Or.inl (branch_weaken a34368126976 a34370224128 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224128 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34368126976 a34368126976 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368126976 a34401681408 ((3,0),false) (by decide +kernel) (by decide +kernel) r238)
  · exact Or.inl (branch_weaken a34368126976 a34502344704 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502344704 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34368126976 a34904997888 ((3,2),false) (by decide +kernel) (by decide +kernel) r230)
  · exact Or.inl (branch_weaken a34368126976 a36515610624 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515610624 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34368126976 a42958061568 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061568 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34368126976 a34368126976 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368126976 a171807080448 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080448 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34368126976 a584123940864 ((4,3),false) (by decide +kernel) (by decide +kernel) r228)

def a8598323200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false)}

def a8598323202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false)}

def a8598323328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,0),false)}

def a8598323712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,0),false)}

def a8598325248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,0),false)}

def a8598331392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,0),false)}

def a8598355968 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,0),false)}

def a8598847488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,0),false)}

def a8600420352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,0),false)}

theorem r532 : RobS (insert first (PHP 5 4)) 3 (↑a8598323200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8598323200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598323200 a8598323202 (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598323200 a8598323202 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8598323200 a8598323208 ((0,1),false) (by decide +kernel) (by decide +kernel) r397)
  · exact Or.inl (branch_weaken a8598323200 a8598323232 ((0,2),false) (by decide +kernel) (by decide +kernel) r375)
  · exact Or.inl (branch_weaken a8598323200 a8598323328 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a8598323712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323712 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8598323200 a8598325248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8598323208 a8598325248 (by decide +kernel) (by decide +kernel) r397))
  · exact Or.inl (branch_weaken a8598323200 a8598331392 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8598323232 a8598331392 (by decide +kernel) (by decide +kernel) r375))
  · exact Or.inl (branch_weaken a8598323200 a8598355968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355968 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a8598454272 ((2,0),false) (by decide +kernel) (by decide +kernel) r255)
  · exact Or.inl (branch_weaken a8598323200 a8598847488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847488 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8598323200 a8600420352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420352 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8598323200 a8598323200 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323200 a8631877632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8598323200 a8732540928 ((3,1),false) (by decide +kernel) (by decide +kernel) r237)
  · exact Or.inl (branch_weaken a8598323200 a9135194112 ((3,2),false) (by decide +kernel) (by decide +kernel) r231)
  · exact Or.inl (branch_weaken a8598323200 a10745806848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a8598323200 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323200 a42958061568 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061568 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a146037276672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276672 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8598323200 a558354137088 ((4,3),false) (by decide +kernel) (by decide +kernel) r229)

def a2155872256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false)}

def a2155872258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,3),false)}

def a2155872264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,3),false)}

def a2155872288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,3),false)}

def a2155872384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,3),false)}

def a2155872768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,3),false)}

def a2155874304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,3),false)}

def a2155880448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,3),false)}

def a2155905024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,3),false)}

theorem r533 : RobS (insert first (PHP 5 4)) 3 (↑a2155872256 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2155872256 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2155872256 a2155872258 (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2155872256 a2155872258 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2155872256 a2155872264 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2155872256 a2155872288 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872288 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2155872256 a2155872384 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a2155872256 a2155872768 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872768 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a2155872256 a2155874304 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155874304 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a2155872256 a2155880448 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880448 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a2155872256 a2155905024 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155905024 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a2155872256 a2156003328 ((2,0),false) (by decide +kernel) (by decide +kernel) r291)
  · exact Or.inl (branch_weaken a2155872256 a2156396544 ((2,1),false) (by decide +kernel) (by decide +kernel) r289)
  · exact Or.inl (branch_weaken a2155872256 a2157969408 ((2,2),false) (by decide +kernel) (by decide +kernel) r287)
  · exact Or.inl (branch_weaken a2155872256 a2155872256 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2155872256 a2189426688 ((3,0),false) (by decide +kernel) (by decide +kernel) r234)
  · exact Or.inl (branch_weaken a2155872256 a2290089984 ((3,1),false) (by decide +kernel) (by decide +kernel) r233)
  · exact Or.inl (branch_weaken a2155872256 a2692743168 ((3,2),false) (by decide +kernel) (by decide +kernel) r232)
  · exact Or.inl (branch_weaken a2155872256 a2155872256 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2155872256 a10745806848 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2155872256 a36515610624 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515610624 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2155872256 a139594825728 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2155872256 a551911686144 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911686144 a551911719018 (by decide +kernel) r485))

def a545259520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false)}

def a545259552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,2),false)}

def a545259648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false)}

def a545260032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,2),false)}

def a545261568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,2),false)}

def a545267712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,2),false)}

def a545292288 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,2),false)}

def a545390592 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false)}

def a545783808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false)}

theorem r534 : RobS (insert first (PHP 5 4)) 3 (↑a545259520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a545259520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545259520 a545259522 (by decide +kernel) r403)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545259520 a545259522 ((0,0),false) (by decide +kernel) (by decide +kernel) r403)
  · exact Or.inl (branch_weaken a545259520 a545259528 ((0,1),false) (by decide +kernel) (by decide +kernel) r400)
  · exact Or.inl (branch_weaken a545259520 a545259552 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259552 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a545259520 a545259648 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259648 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a545259520 a545260032 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a545259522 a545260032 (by decide +kernel) (by decide +kernel) r403))
  · exact Or.inl (branch_weaken a545259520 a545261568 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a545259528 a545261568 (by decide +kernel) (by decide +kernel) r400))
  · exact Or.inl (branch_weaken a545259520 a545267712 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267712 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a545259520 a545292288 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a545259520 a545390592 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390592 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a545259520 a545783808 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783808 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a545259520 a547356672 ((2,2),false) (by decide +kernel) (by decide +kernel) r288)
  · exact Or.inl (branch_weaken a545259520 a545259520 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259520 a578813952 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813952 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a545259520 a679477248 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477248 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a545259520 a545259520 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259520 a2692743168 ((3,3),false) (by decide +kernel) (by decide +kernel) r232)
  · exact Or.inl (branch_weaken a545259520 a9135194112 ((4,0),false) (by decide +kernel) (by decide +kernel) r231)
  · exact Or.inl (branch_weaken a545259520 a34904997888 ((4,1),false) (by decide +kernel) (by decide +kernel) r230)
  · exact Or.inl (branch_weaken a545259520 a137984212992 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212992 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a545259520 a550301073408 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073408 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a142606336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false)}

def a142606344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false)}

def a142606464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false)}

def a142606848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false)}

def a142608384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false)}

def a142614528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false)}

def a142639104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false)}

def a142737408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false)}

def a144703488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false)}

theorem r535 : RobS (insert first (PHP 5 4)) 3 (↑a142606336 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a142606336 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142606336 a142606338 (by decide +kernel) r404)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142606336 a142606338 ((0,0),false) (by decide +kernel) (by decide +kernel) r404)
  · exact Or.inl (branch_weaken a142606336 a142606344 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a142606336 a142606368 ((0,2),false) (by decide +kernel) (by decide +kernel) r399)
  · exact Or.inl (branch_weaken a142606336 a142606464 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606848 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a142606338 a142606848 (by decide +kernel) (by decide +kernel) r404))
  · exact Or.inl (branch_weaken a142606336 a142608384 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608384 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a142606336 a142614528 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a142606368 a142614528 (by decide +kernel) (by decide +kernel) r399))
  · exact Or.inl (branch_weaken a142606336 a142639104 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639104 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142737408 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737408 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a142606336 a143130624 ((2,1),false) (by decide +kernel) (by decide +kernel) r293)
  · exact Or.inl (branch_weaken a142606336 a144703488 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703488 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a142606336 a142606336 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606336 a176160768 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a142606336 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606336 a679477248 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477248 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a142606336 a2290089984 ((3,3),false) (by decide +kernel) (by decide +kernel) r233)
  · exact Or.inl (branch_weaken a142606336 a8732540928 ((4,0),false) (by decide +kernel) (by decide +kernel) r237)
  · exact Or.inl (branch_weaken a142606336 a34502344704 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502344704 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a142606336 a137581559808 ((4,2),false) (by decide +kernel) (by decide +kernel) r235)
  · exact Or.inl (branch_weaken a142606336 a549898420224 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420224 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a41943040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false)}

def a41943042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false)}

def a41943168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false)}

def a41943552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,0),false)}

def a41945088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,0),false)}

def a41951232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,0),false)}

def a41975808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,0),false)}

def a42467328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false)}

def a44040192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false)}

theorem r536 : RobS (insert first (PHP 5 4)) 3 (↑a41943040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a41943040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41943040 a41943042 (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41943040 a41943042 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a41943040 a41943048 ((0,1),false) (by decide +kernel) (by decide +kernel) r402)
  · exact Or.inl (branch_weaken a41943040 a41943072 ((0,2),false) (by decide +kernel) (by decide +kernel) r401)
  · exact Or.inl (branch_weaken a41943040 a41943168 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a41943552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943552 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a41943040 a41945088 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a41943048 a41945088 (by decide +kernel) (by decide +kernel) r402))
  · exact Or.inl (branch_weaken a41943040 a41951232 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a41943072 a41951232 (by decide +kernel) (by decide +kernel) r401))
  · exact Or.inl (branch_weaken a41943040 a41975808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975808 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a42074112 ((2,0),false) (by decide +kernel) (by decide +kernel) r294)
  · exact Or.inl (branch_weaken a41943040 a42467328 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a41943040 a44040192 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040192 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a41943040 a41943040 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943040 a41943040 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943040 a176160768 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a578813952 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813952 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a41943040 a2189426688 ((3,3),false) (by decide +kernel) (by decide +kernel) r234)
  · exact Or.inl (branch_weaken a41943040 a8631877632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a41943040 a34401681408 ((4,1),false) (by decide +kernel) (by decide +kernel) r238)
  · exact Or.inl (branch_weaken a41943040 a137480896512 ((4,2),false) (by decide +kernel) (by decide +kernel) r236)
  · exact Or.inl (branch_weaken a41943040 a549797756928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a137441050624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,2),false)}

def a137441050626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,2),false)}

def a137441050632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,2),false)}

def a137441050656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,2),false)}

def a137441050752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,2),false)}

def a137441051136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,2),false)}

def a137441052672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,2),false)}

def a137441058816 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,2),false)}

def a137441083392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,2),false)}

theorem r537 : RobS (insert first (PHP 5 4)) 3 (↑a137441050624 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137441050624 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137441050624 a137441050626 (by decide +kernel) (cube_mono a137441050626 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137441050624 a137441050626 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050626 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137441050624 a137441050632 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137441050624 a137441050656 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050656 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137441050624 a137441050752 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050752 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137441050624 a137441051136 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441051136 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137441050624 a137441052672 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052672 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137441050624 a137441058816 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441058816 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137441050624 a137441083392 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083392 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137441050624 a137441181696 ((2,0),false) (by decide +kernel) (by decide +kernel) r247)
  · exact Or.inl (branch_weaken a137441050624 a137441574912 ((2,1),false) (by decide +kernel) (by decide +kernel) r245)
  · exact Or.inl (branch_weaken a137441050624 a137441050624 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441050624 a137449439232 ((2,3),false) (by decide +kernel) (by decide +kernel) r243)
  · exact Or.inl (branch_weaken a137441050624 a137474605056 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605056 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137441050624 a137575268352 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137441050624 a137977921536 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137977921536 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137441050624 a139588534272 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534272 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137441050624 a146030985216 ((4,0),false) (by decide +kernel) (by decide +kernel) r241)
  · exact Or.inl (branch_weaken a137441050624 a171800788992 ((4,1),false) (by decide +kernel) (by decide +kernel) r240)
  · exact Or.inl (branch_weaken a137441050624 a137441050624 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441050624 a687196864512 ((4,3),false) (by decide +kernel) (by decide +kernel) r239)

def a549757911040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,3),false)}

def a549757911072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,3),false)}

def a549757911168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,3),false)}

def a549757911552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,3),false)}

def a549757913088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,3),false)}

def a549757919232 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,3),false)}

def a549757943808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,3),false)}

def a549758042112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,3),false)}

def a549758435328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,3),false)}

theorem r538 : RobS (insert first (PHP 5 4)) 3 (↑a549757911040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549757911040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757911040 a549757911042 (by decide +kernel) r412)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757911040 a549757911042 ((0,0),false) (by decide +kernel) (by decide +kernel) r412)
  · exact Or.inl (branch_weaken a549757911040 a549757911048 ((0,1),false) (by decide +kernel) (by decide +kernel) r411)
  · exact Or.inl (branch_weaken a549757911040 a549757911072 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911072 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549757911168 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911168 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549757911552 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549757911042 a549757911552 (by decide +kernel) (by decide +kernel) r412))
  · exact Or.inl (branch_weaken a549757911040 a549757913088 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549757911048 a549757913088 (by decide +kernel) (by decide +kernel) r411))
  · exact Or.inl (branch_weaken a549757911040 a549757919232 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919232 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549757943808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943808 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549758042112 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042112 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549758435328 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a549757911040 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911040 a549766299648 ((2,3),false) (by decide +kernel) (by decide +kernel) r242)
  · exact Or.inl (branch_weaken a549757911040 a549791465472 ((3,0),false) (by decide +kernel) (by decide +kernel) r274)
  · exact Or.inl (branch_weaken a549757911040 a549892128768 ((3,1),false) (by decide +kernel) (by decide +kernel) r272)
  · exact Or.inl (branch_weaken a549757911040 a550294781952 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781952 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a551905394688 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394688 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a558347845632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845632 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a584117649408 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649408 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549757911040 a687196864512 ((4,2),false) (by decide +kernel) (by decide +kernel) r239)
  · exact Or.inl (branch_weaken a549757911040 a549757911040 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a34361835520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,1),false)}

def a34361835528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false)}

def a34361835552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,1),false)}

def a34361836032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,1),false)}

def a34361837568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,1),false)}

def a34361843712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,1),false)}

def a34361868288 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,1),false)}

def a34361966592 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,1),false)}

theorem r539 : RobS (insert first (PHP 5 4)) 3 (↑a34361835520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34361835520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34361835520 a34361835522 (by decide +kernel) r414)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34361835520 a34361835522 ((0,0),false) (by decide +kernel) (by decide +kernel) r414)
  · exact Or.inl (branch_weaken a34361835520 a34361835528 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835528 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34361835520 a34361835552 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835552 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34361835520 a34361835648 ((0,3),false) (by decide +kernel) (by decide +kernel) r371)
  · exact Or.inl (branch_weaken a34361835520 a34361836032 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34361835522 a34361836032 (by decide +kernel) (by decide +kernel) r414))
  · exact Or.inl (branch_weaken a34361835520 a34361837568 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361837568 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34361835520 a34361843712 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361843712 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34361835520 a34361868288 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34361835648 a34361868288 (by decide +kernel) (by decide +kernel) r371))
  · exact Or.inl (branch_weaken a34361835520 a34361966592 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966592 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34361835520 a34362359808 ((2,1),false) (by decide +kernel) (by decide +kernel) r256)
  · exact Or.inl (branch_weaken a34361835520 a34361835520 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361835520 a34370224128 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224128 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34361835520 a34395389952 ((3,0),false) (by decide +kernel) (by decide +kernel) r278)
  · exact Or.inl (branch_weaken a34361835520 a34496053248 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496053248 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34361835520 a34898706432 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898706432 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34361835520 a36509319168 ((3,3),false) (by decide +kernel) (by decide +kernel) r260)
  · exact Or.inl (branch_weaken a34361835520 a42951770112 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770112 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34361835520 a34361835520 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361835520 a171800788992 ((4,2),false) (by decide +kernel) (by decide +kernel) r240)
  · exact Or.inl (branch_weaken a34361835520 a584117649408 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649408 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8592031744 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false)}

def a8592031746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false)}

def a8592031776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,0),false)}

def a8592032256 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,0),false)}

def a8592033792 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,0),false)}

def a8592039936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,0),false)}

def a8592064512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,0),false)}

def a8592556032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,0),false)}

theorem r540 : RobS (insert first (PHP 5 4)) 3 (↑a8592031744 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8592031744 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592031744 a8592031746 (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592031744 a8592031746 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8592031744 a8592031752 ((0,1),false) (by decide +kernel) (by decide +kernel) r413)
  · exact Or.inl (branch_weaken a8592031744 a8592031776 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031776 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8592031744 a8592031872 ((0,3),false) (by decide +kernel) (by decide +kernel) r372)
  · exact Or.inl (branch_weaken a8592031744 a8592032256 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592032256 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8592031744 a8592033792 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8592031752 a8592033792 (by decide +kernel) (by decide +kernel) r413))
  · exact Or.inl (branch_weaken a8592031744 a8592039936 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039936 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8592031744 a8592064512 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8592031872 a8592064512 (by decide +kernel) (by decide +kernel) r372))
  · exact Or.inl (branch_weaken a8592031744 a8592162816 ((2,0),false) (by decide +kernel) (by decide +kernel) r257)
  · exact Or.inl (branch_weaken a8592031744 a8592556032 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8592031744 a8592031744 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031744 a8600420352 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420352 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8592031744 a8625586176 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586176 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8592031744 a8726249472 ((3,1),false) (by decide +kernel) (by decide +kernel) r277)
  · exact Or.inl (branch_weaken a8592031744 a9128902656 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902656 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8592031744 a10739515392 ((3,3),false) (by decide +kernel) (by decide +kernel) r261)
  · exact Or.inl (branch_weaken a8592031744 a8592031744 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031744 a42951770112 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770112 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8592031744 a146030985216 ((4,2),false) (by decide +kernel) (by decide +kernel) r241)
  · exact Or.inl (branch_weaken a8592031744 a558347845632 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845632 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a10485760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false)}

def a10485762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false)}

def a10485768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false)}

def a10486272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false)}

def a10487808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false)}

def a10493952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false)}

def a10518528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false)}

theorem r541 : RobS (insert first (PHP 5 4)) 3 (↑a10485760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10485760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10485760 a10485762 (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10485760 a10485762 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a10485760 a10485768 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485768 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a10485760 a10485792 ((0,2),false) (by decide +kernel) (by decide +kernel) r376)
  · exact Or.inl (branch_weaken a10485760 a10485888 ((0,3),false) (by decide +kernel) (by decide +kernel) r373)
  · exact Or.inl (branch_weaken a10485760 a10486272 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10486272 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a10485760 a10487808 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487808 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a10485760 a10493952 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10485792 a10493952 (by decide +kernel) (by decide +kernel) r376))
  · exact Or.inl (branch_weaken a10485760 a10518528 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10485888 a10518528 (by decide +kernel) (by decide +kernel) r373))
  · exact Or.inl (branch_weaken a10485760 a34504837128 ((2,0),false) (by decide +kernel) (by decide +kernel) r483)
  · exact Or.inl (branch_weaken a10485760 a8634565122 ((2,1),false) (by decide +kernel) (by decide +kernel) r484)
  · exact Or.inl (branch_weaken a10485760 a10485760 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485760 a10485760 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485760 a44040192 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040192 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a10485760 a144703488 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703488 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a10485760 a547356672 ((3,2),false) (by decide +kernel) (by decide +kernel) r288)
  · exact Or.inl (branch_weaken a10485760 a2157969408 ((3,3),false) (by decide +kernel) (by decide +kernel) r287)
  · exact Or.inl (branch_weaken a10485760 a8600420352 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420352 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a10485760 a34370224128 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224128 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a10485760 a137449439232 ((4,2),false) (by decide +kernel) (by decide +kernel) r243)
  · exact Or.inl (branch_weaken a10485760 a549766299648 ((4,3),false) (by decide +kernel) (by decide +kernel) r242)

def a8912896 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false)}

def a8912898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false)}

def a8912928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false)}

def a8913408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false)}

def a8914944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false)}

def a8921088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false)}

def a8945664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false)}

theorem r542 : RobS (insert first (PHP 5 4)) 3 (↑a8912896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8912896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8912896 a8912898 (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8912896 a8912898 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8912896 a8912904 ((0,1),false) (by decide +kernel) (by decide +kernel) r407)
  · exact Or.inl (branch_weaken a8912896 a8912928 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912928 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8912896 a8913024 ((0,3),false) (by decide +kernel) (by decide +kernel) r377)
  · exact Or.inl (branch_weaken a8912896 a8913408 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913408 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8912896 a8914944 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8912904 a8914944 (by decide +kernel) (by decide +kernel) r407))
  · exact Or.inl (branch_weaken a8912896 a8921088 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921088 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8912896 a8945664 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8913024 a8945664 (by decide +kernel) (by decide +kernel) r377))
  · exact Or.inl (branch_weaken a8912896 a137985925152 ((2,0),false) (by decide +kernel) (by decide +kernel) r482)
  · exact Or.inl (branch_weaken a8912896 a8912896 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912896 a8634565122 ((2,2),false) (by decide +kernel) (by decide +kernel) r484)
  · exact Or.inl (branch_weaken a8912896 a8912896 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912896 a42467328 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467328 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8912896 a143130624 ((3,1),false) (by decide +kernel) (by decide +kernel) r293)
  · exact Or.inl (branch_weaken a8912896 a545783808 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783808 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8912896 a2156396544 ((3,3),false) (by decide +kernel) (by decide +kernel) r289)
  · exact Or.inl (branch_weaken a8912896 a8598847488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847488 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8912896 a34368651264 ((4,1),false) (by decide +kernel) (by decide +kernel) r254)
  · exact Or.inl (branch_weaken a8912896 a137447866368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866368 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8912896 a549764726784 ((4,3),false) (by decide +kernel) (by decide +kernel) r244)

def a2621440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false)}

def a2621442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false)}

def a2621568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false)}

def a2621952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false)}

def a2623488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false)}

def a2629632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false)}

def a2654208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false)}

def a36175872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false)}

def a2150105088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false)}

theorem r543 : RobS (insert first (PHP 5 4)) 3 (↑a2621440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2621440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621440 a2621442 (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r484))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621440 a2621442 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2621440 a2621448 ((0,1),false) (by decide +kernel) (by decide +kernel) r409)
  · exact Or.inl (branch_weaken a2621440 a2621472 ((0,2),false) (by decide +kernel) (by decide +kernel) r378)
  · exact Or.inl (branch_weaken a2621440 a2621568 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621568 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a2621952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621952 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2621440 a2623488 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2621448 a2623488 (by decide +kernel) (by decide +kernel) r409))
  · exact Or.inl (branch_weaken a2621440 a2629632 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2621472 a2629632 (by decide +kernel) (by decide +kernel) r378))
  · exact Or.inl (branch_weaken a2621440 a2654208 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654208 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_21034 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a551910277248 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2621440 a2621440 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621440 a2621440 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621440 a8634565122 ((2,3),false) (by decide +kernel) (by decide +kernel) r484)
  · exact Or.inl (branch_weaken a2621440 a36175872 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175872 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2621440 a136839168 ((3,1),false) (by decide +kernel) (by decide +kernel) r295)
  · exact Or.inl (branch_weaken a2621440 a539492352 ((3,2),false) (by decide +kernel) (by decide +kernel) r290)
  · exact Or.inl (branch_weaken a2621440 a2150105088 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2621440 a8592556032 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556032 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2621440 a34362359808 ((4,1),false) (by decide +kernel) (by decide +kernel) r256)
  · exact Or.inl (branch_weaken a2621440 a137441574912 ((4,2),false) (by decide +kernel) (by decide +kernel) r245)
  · exact Or.inl (branch_weaken a2621440 a549758435328 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435328 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r543

end RUPResearch.KernelDominance6
