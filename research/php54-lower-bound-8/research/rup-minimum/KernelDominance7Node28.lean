import KernelDominance7Node27

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a549755814016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,3),false)}

def a549755814528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,3),false)}

def a549755816064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,3),false)}

def a549755822208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,3),false)}

def a549755846784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,3),false)}

def a584115552384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false),((4,3),false)}

theorem r448 : RobS (insert first (PHP 5 4)) 3 (↑a549755814016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755814016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814016 a549755814018 (by decide +kernel) r232)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814016 a549755814018 ((0,0),false) (by decide +kernel) (by decide +kernel) r232)
  · exact Or.inl (branch_weaken a549755814016 a549755814024 ((0,1),false) (by decide +kernel) (by decide +kernel) r231)
  · exact Or.inl (branch_weaken a549755814016 a549755814048 ((0,2),false) (by decide +kernel) (by decide +kernel) r229)
  · exact Or.inl (branch_weaken a549755814016 a549755814016 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814016 a549755814528 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814528 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549755814016 a549755816064 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816064 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549755814016 a549755822208 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822208 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549755814016 a549755846784 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846784 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549755945088 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945088 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549756338304 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338304 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549757911168 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911168 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549764202624 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202624 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549755814016 a549789368448 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a549890031744 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a550292684928 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755814016 a551903297664 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a549755814016 a558345748608 ((4,0),false) (by decide +kernel) (by decide +kernel) r219)
  · exact Or.inl (branch_weaken a549755814016 a584115552384 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115552384) (by decide +kernel) (transport p5_40123 p4_3102 a522 a584115552384 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549755814016 a687194767488 ((4,2),false) (by decide +kernel) (by decide +kernel) r218)
  · exact Or.inl (branch_weaken a549755814016 a549755814016 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,2),false)}

def a137438953602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,2),false)}

def a137438953608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,2),false)}

def a137438954112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,2),false)}

def a137438955648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,2),false)}

def a137438961792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,2),false)}

def a137438986368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,2),false)}

def a171798691968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false),((4,2),false)}

theorem r449 : RobS (insert first (PHP 5 4)) 3 (↑a137438953600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953600 a137438953602 (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953600 a137438953602 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953600 a137438953608 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953600 a137438953632 ((0,2),false) (by decide +kernel) (by decide +kernel) r230)
  · exact Or.inl (branch_weaken a137438953600 a137438953600 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953600 a137438954112 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438986242 a137438954112 (by decide +kernel) (by decide +kernel) r346))
  · exact Or.inl (branch_weaken a137438953600 a137438955648 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438986248 a137438955648 (by decide +kernel) (by decide +kernel) r345))
  · exact Or.inl (branch_weaken a137438953600 a137438961792 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961792 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953600 a137438986368 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a137439084672 ((2,0),false) (by decide +kernel) (by decide +kernel) r327)
  · exact Or.inl (branch_weaken a137438953600 a137439477888 ((2,1),false) (by decide +kernel) (by decide +kernel) r325)
  · exact Or.inl (branch_weaken a137438953600 a137441050752 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050752 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953600 a137447342208 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342208 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a137472508032 ((3,0),false) (by decide +kernel) (by decide +kernel) r225)
  · exact Or.inl (branch_weaken a137438953600 a137573171328 ((3,1),false) (by decide +kernel) (by decide +kernel) r224)
  · exact Or.inl (branch_weaken a137438953600 a137975824512 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824512 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953600 a139586437248 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437248 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a146028888192 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888192 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953600 a171798691968 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171798691968) (by decide +kernel) (transport p5_40123 p4_1230 a8202 a171798691968 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a137438953600 a137438953600 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953600 a687194767488 ((4,3),false) (by decide +kernel) (by decide +kernel) r218)

def a8589934720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false)}

def a8589934728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false)}

def a8589934752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,0),false)}

def a8589935232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,0),false)}

def a8589936768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,0),false)}

def a8589942912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,0),false)}

def a8589967488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,0),false)}

def a42949673088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,1),false)}

theorem r450 : RobS (insert first (PHP 5 4)) 3 (↑a8589934720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934720 a8589934722 (by decide +kernel) r237)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934720 a8589934722 ((0,0),false) (by decide +kernel) (by decide +kernel) r237)
  · exact Or.inl (branch_weaken a8589934720 a8589934728 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934720 a8589934752 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934752 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934720 a8589934720 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934720 a8589935232 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935232 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934720 a8589936768 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589967368 a8589936768 (by decide +kernel) (by decide +kernel) r347))
  · exact Or.inl (branch_weaken a8589934720 a8589942912 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589967392 a8589942912 (by decide +kernel) (by decide +kernel) r341))
  · exact Or.inl (branch_weaken a8589934720 a8589967488 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8590065792 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065792 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934720 a8590459008 ((2,1),false) (by decide +kernel) (by decide +kernel) r329)
  · exact Or.inl (branch_weaken a8589934720 a8592031872 ((2,2),false) (by decide +kernel) (by decide +kernel) r323)
  · exact Or.inl (branch_weaken a8589934720 a8598323328 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323328 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8623489152 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934720 a8724152448 ((3,1),false) (by decide +kernel) (by decide +kernel) r226)
  · exact Or.inl (branch_weaken a8589934720 a9126805632 ((3,2),false) (by decide +kernel) (by decide +kernel) r223)
  · exact Or.inl (branch_weaken a8589934720 a10737418368 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a8589934720 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934720 a42949673088 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949673088) (by decide +kernel) (transport p5_40123 p4_0132 a8202 a42949673088 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8589934720 a146028888192 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888192 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934720 a558345748608 ((4,3),false) (by decide +kernel) (by decide +kernel) r219)

def a2147483776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false)}

def a2147484288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,3),false)}

def a2147485824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,3),false)}

def a2147491968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,3),false)}

def a2147516544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,3),false)}

def a36507222144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,1),false)}

theorem r451 : RobS (insert first (PHP 5 4)) 3 (↑a2147483776 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483776 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483776 a2147483778 (by decide +kernel) r243)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483776 a2147483778 ((0,0),false) (by decide +kernel) (by decide +kernel) r243)
  · exact Or.inl (branch_weaken a2147483776 a2147483784 ((0,1),false) (by decide +kernel) (by decide +kernel) r242)
  · exact Or.inl (branch_weaken a2147483776 a2147483808 ((0,2),false) (by decide +kernel) (by decide +kernel) r241)
  · exact Or.inl (branch_weaken a2147483776 a2147483776 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483776 a2147484288 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484288 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a2147483776 a2147485824 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485824 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a2147483776 a2147491968 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491968 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a2147483776 a2147516544 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516544 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2147614848 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614848 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2148008064 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008064 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2149580928 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580928 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a2155872384 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872384 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a2147483776 a2181038208 ((3,0),false) (by decide +kernel) (by decide +kernel) r222)
  · exact Or.inl (branch_weaken a2147483776 a2281701504 ((3,1),false) (by decide +kernel) (by decide +kernel) r220)
  · exact Or.inl (branch_weaken a2147483776 a2684354688 ((3,2),false) (by decide +kernel) (by decide +kernel) r221)
  · exact Or.inl (branch_weaken a2147483776 a2147483776 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483776 a10737418368 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a36507222144 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507222144) (by decide +kernel) (transport p5_03412 p4_3102 a524802 a36507222144 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2147483776 a139586437248 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437248 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483776 a551903297664 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))

def a134217856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false)}

def a134217858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false)}

def a134217888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false)}

def a134218368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false)}

def a134219904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false)}

def a134226048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false)}

def a134250624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false)}

def a34493956224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,1),false)}

theorem r452 : RobS (insert first (PHP 5 4)) 3 (↑a134217856 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217856 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217856 a134217858 (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217856 a134217858 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134217864 ((0,1),false) (by decide +kernel) (by decide +kernel) r250)
  · exact Or.inl (branch_weaken a134217856 a134217888 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217888 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134217856 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217856 a134218368 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134250498 a134218368 (by decide +kernel) (by decide +kernel) r351))
  · exact Or.inl (branch_weaken a134217856 a134219904 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219904 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134226048 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134250528 a134226048 (by decide +kernel) (by decide +kernel) r350))
  · exact Or.inl (branch_weaken a134217856 a134250624 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250624 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134348928 ((2,0),false) (by decide +kernel) (by decide +kernel) r301)
  · exact Or.inl (branch_weaken a134217856 a134742144 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742144 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a136315008 ((2,2),false) (by decide +kernel) (by decide +kernel) r299)
  · exact Or.inl (branch_weaken a134217856 a142606464 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606464 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a167772288 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a134217856 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217856 a671088768 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217856 a2281701504 ((3,3),false) (by decide +kernel) (by decide +kernel) r220)
  · exact Or.inl (branch_weaken a134217856 a8724152448 ((4,0),false) (by decide +kernel) (by decide +kernel) r226)
  · exact Or.inl (branch_weaken a134217856 a34493956224 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34493956224) (by decide +kernel) (transport p5_34012 p4_1302 a524802 a34493956224 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134217856 a137573171328 ((4,2),false) (by decide +kernel) (by decide +kernel) r224)
  · exact Or.inl (branch_weaken a134217856 a549890031744 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a536871040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false)}

def a536871042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false)}

def a536871048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false)}

def a536871552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,2),false)}

def a536873088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,2),false)}

def a536879232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,2),false)}

def a536903808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,2),false)}

def a34896609408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,1),false)}

theorem r453 : RobS (insert first (PHP 5 4)) 3 (↑a536871040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536871040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536871040 a536871042 (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536871040 a536871042 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536871040 a536871048 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871048 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536871040 a536871072 ((0,2),false) (by decide +kernel) (by decide +kernel) r259)
  · exact Or.inl (branch_weaken a536871040 a536871040 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871040 a536871552 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536903682 a536871552 (by decide +kernel) (by decide +kernel) r353))
  · exact Or.inl (branch_weaken a536871040 a536873088 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536903688 a536873088 (by decide +kernel) (by decide +kernel) r348))
  · exact Or.inl (branch_weaken a536871040 a536879232 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879232 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536871040 a536903808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903808 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536871040 a537002112 ((2,0),false) (by decide +kernel) (by decide +kernel) r305)
  · exact Or.inl (branch_weaken a536871040 a537395328 ((2,1),false) (by decide +kernel) (by decide +kernel) r284)
  · exact Or.inl (branch_weaken a536871040 a538968192 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968192 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536871040 a545259648 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259648 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536871040 a570425472 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425472 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536871040 a671088768 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536871040 a536871040 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871040 a2684354688 ((3,3),false) (by decide +kernel) (by decide +kernel) r221)
  · exact Or.inl (branch_weaken a536871040 a9126805632 ((4,0),false) (by decide +kernel) (by decide +kernel) r223)
  · exact Or.inl (branch_weaken a536871040 a34896609408 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34896609408) (by decide +kernel) (transport p5_43012 p4_1230 a2099202 a34896609408 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a536871040 a137975824512 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824512 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536871040 a550292684928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a33554560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false)}

def a33554568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false)}

def a33554592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false)}

def a33555072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false)}

def a33556608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false)}

def a33562752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false)}

def a33587328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false)}

def a34393292928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false)}

theorem r454 : RobS (insert first (PHP 5 4)) 3 (↑a33554560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554560 a33554562 (by decide +kernel) r260)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554560 a33554562 ((0,0),false) (by decide +kernel) (by decide +kernel) r260)
  · exact Or.inl (branch_weaken a33554560 a33554568 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554560 a33554592 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554592 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554560 a33554560 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554560 a33555072 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555072 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554560 a33556608 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33587208 a33556608 (by decide +kernel) (by decide +kernel) r349))
  · exact Or.inl (branch_weaken a33554560 a33562752 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33587232 a33562752 (by decide +kernel) (by decide +kernel) r352))
  · exact Or.inl (branch_weaken a33554560 a33587328 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587328 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a33685632 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685632 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554560 a34078848 ((2,1),false) (by decide +kernel) (by decide +kernel) r285)
  · exact Or.inl (branch_weaken a33554560 a35651712 ((2,2),false) (by decide +kernel) (by decide +kernel) r304)
  · exact Or.inl (branch_weaken a33554560 a41943168 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943168 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a33554560 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554560 a167772288 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a570425472 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425472 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554560 a2181038208 ((3,3),false) (by decide +kernel) (by decide +kernel) r222)
  · exact Or.inl (branch_weaken a33554560 a8623489152 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554560 a34393292928 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393292928) (by decide +kernel) (transport p5_34012 p4_0132 a2099202 a34393292928 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a33554560 a137472508032 ((4,2),false) (by decide +kernel) (by decide +kernel) r225)
  · exact Or.inl (branch_weaken a33554560 a549789368448 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a549755813920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,3),false)}

def a549755813922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,3),false)}

def a549755813928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,3),false)}

def a549755814432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,3),false)}

def a549755815968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,3),false)}

def a549755822112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,3),false)}

def a549755846688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,3),false)}

def a584115552288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,1),false),((4,3),false)}

theorem r455 : RobS (insert first (PHP 5 4)) 3 (↑a549755813920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813920 a549755813922 (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813920 a549755813922 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813920 a549755813928 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813920 a549755813920 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813920 a549755814048 ((0,3),false) (by decide +kernel) (by decide +kernel) r229)
  · exact Or.inl (branch_weaken a549755813920 a549755814432 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755822082 a549755814432 (by decide +kernel) (by decide +kernel) r358))
  · exact Or.inl (branch_weaken a549755813920 a549755815968 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755822088 a549755815968 (by decide +kernel) (by decide +kernel) r357))
  · exact Or.inl (branch_weaken a549755813920 a549755822112 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822112 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a549755846688 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846688 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813920 a549755944992 ((2,0),false) (by decide +kernel) (by decide +kernel) r328)
  · exact Or.inl (branch_weaken a549755813920 a549756338208 ((2,1),false) (by decide +kernel) (by decide +kernel) r326)
  · exact Or.inl (branch_weaken a549755813920 a549757911072 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911072 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a549764202528 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202528 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813920 a549789368352 ((3,0),false) (by decide +kernel) (by decide +kernel) r269)
  · exact Or.inl (branch_weaken a549755813920 a549890031648 ((3,1),false) (by decide +kernel) (by decide +kernel) r267)
  · exact Or.inl (branch_weaken a549755813920 a550292684832 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684832 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a551903297568 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297568 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813920 a558345748512 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748512 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813920 a584115552288 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115552288) (by decide +kernel) (transport p5_40123 p4_1320 a8202 a584115552288 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549755813920 a687194767392 ((4,2),false) (by decide +kernel) (by decide +kernel) r227)
  · exact Or.inl (branch_weaken a549755813920 a549755813920 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,2),false)}

def a137438954016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,2),false)}

def a137438955552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,2),false)}

def a137438961696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,2),false)}

def a137438986272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,2),false)}

def a171798691872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,1),false),((4,2),false)}

theorem r456 : RobS (insert first (PHP 5 4)) 3 (↑a137438953504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953504 a137438953506 (by decide +kernel) r234)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953504 a137438953506 ((0,0),false) (by decide +kernel) (by decide +kernel) r234)
  · exact Or.inl (branch_weaken a137438953504 a137438953512 ((0,1),false) (by decide +kernel) (by decide +kernel) r233)
  · exact Or.inl (branch_weaken a137438953504 a137438953504 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953504 a137438953632 ((0,3),false) (by decide +kernel) (by decide +kernel) r230)
  · exact Or.inl (branch_weaken a137438953504 a137438954016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954016 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137438953504 a137438955552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955552 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137438953504 a137438961696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961696 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137438953504 a137438986272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986272 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137438953504 a137439084576 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084576 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137438953504 a137439477792 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477792 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137438953504 a137441050656 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050656 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137438953504 a137447342112 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342112 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a137438953504 a137472507936 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507936 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953504 a137573171232 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953504 a137975824416 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824416 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a137438953504 a139586437152 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437152 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953504 a146028888096 ((4,0),false) (by decide +kernel) (by decide +kernel) r228)
  · exact Or.inl (branch_weaken a137438953504 a171798691872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171798691872) (by decide +kernel) (transport p5_40123 p4_2103 a522 a171798691872 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137438953504 a137438953504 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953504 a687194767392 ((4,3),false) (by decide +kernel) (by decide +kernel) r227)

def a8589934624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false)}

def a8589934632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,0),false)}

def a8589935136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,0),false)}

def a8589936672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,0),false)}

def a8589942816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,0),false)}

def a42949672992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false),((4,1),false)}

theorem r457 : RobS (insert first (PHP 5 4)) 3 (↑a8589934624 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934624 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934624 a8589934626 (by decide +kernel) r238)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934624 a8589934626 ((0,0),false) (by decide +kernel) (by decide +kernel) r238)
  · exact Or.inl (branch_weaken a8589934624 a8589934632 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934624 a8589934624 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934624 a8589934752 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934752 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934624 a8589935136 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935136 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934624 a8589936672 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589942792 a8589936672 (by decide +kernel) (by decide +kernel) r359))
  · exact Or.inl (branch_weaken a8589934624 a8589942816 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942816 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934624 a8589967392 ((1,3),false) (by decide +kernel) (by decide +kernel) r341)
  · exact Or.inl (branch_weaken a8589934624 a8590065696 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065696 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934624 a8590458912 ((2,1),false) (by decide +kernel) (by decide +kernel) r330)
  · exact Or.inl (branch_weaken a8589934624 a8592031776 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031776 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934624 a8598323232 ((2,3),false) (by decide +kernel) (by decide +kernel) r324)
  · exact Or.inl (branch_weaken a8589934624 a8623489056 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489056 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934624 a8724152352 ((3,1),false) (by decide +kernel) (by decide +kernel) r271)
  · exact Or.inl (branch_weaken a8589934624 a9126805536 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805536 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8589934624 a10737418272 ((3,3),false) (by decide +kernel) (by decide +kernel) r240)
  · exact Or.inl (branch_weaken a8589934624 a8589934624 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934624 a42949672992 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672992) (by decide +kernel) (transport p5_40123 p4_0123 a8202 a42949672992 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a8589934624 a146028888096 ((4,2),false) (by decide +kernel) (by decide +kernel) r228)
  · exact Or.inl (branch_weaken a8589934624 a558345748512 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748512 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false)}

def a672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false)}

def a2208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false)}

def a131232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false)}

def a524448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false)}

def a34359738528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,1),false)}

theorem r458 : RobS (insert first (PHP 5 4)) 3 (↑a160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a160 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a160 a34494482598 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a160 a8623620777 ((0,1),false) (by decide +kernel) (by decide +kernel) r392)
  · exact Or.inl (branch_weaken a160 a160 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a160 a160 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a160 a672 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a672 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a160 a2208 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2208 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a160 a8352 ((1,2),false) (by decide +kernel) (by decide +kernel) r354)
  · exact Or.inl (branch_weaken a160 a32928 ((1,3),false) (by decide +kernel) (by decide +kernel) r342)
  · exact Or.inl (branch_weaken a160 a131232 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131232 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a160 a524448 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524448 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a160 a2097312 ((2,2),false) (by decide +kernel) (by decide +kernel) r319)
  · exact Or.inl (branch_weaken a160 a8388768 ((2,3),false) (by decide +kernel) (by decide +kernel) r317)
  · exact Or.inl (branch_weaken a160 a33554592 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554592 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a160 a134217888 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217888 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a160 a536871072 ((3,2),false) (by decide +kernel) (by decide +kernel) r259)
  · exact Or.inl (branch_weaken a160 a2147483808 ((3,3),false) (by decide +kernel) (by decide +kernel) r241)
  · exact Or.inl (branch_weaken a160 a8589934752 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934752 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a160 a34359738528 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738528) (by decide +kernel) (transport p5_04123 p4_2310 a8202 a34359738528 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a160 a137438953632 ((4,2),false) (by decide +kernel) (by decide +kernel) r230)
  · exact Or.inl (branch_weaken a160 a549755814048 ((4,3),false) (by decide +kernel) (by decide +kernel) r229)

def a136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false)}

def a648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false)}

def a8328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false)}

def a131208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false)}

def a2097288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false)}

def a34359738504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false)}

theorem r459 : RobS (insert first (PHP 5 4)) 3 (↑a136 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a136 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136 a137977929882 (by decide +kernel) r391)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136 a137977929882 ((0,0),false) (by decide +kernel) (by decide +kernel) r391)
  · exact Or.inl (branch_weaken a136 a136 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136 a8623620777 ((0,2),false) (by decide +kernel) (by decide +kernel) r392)
  · exact Or.inl (branch_weaken a136 a136 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136 a648 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a648 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a136 a2184 ((1,1),false) (by decide +kernel) (by decide +kernel) r360)
  · exact Or.inl (branch_weaken a136 a8328 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a136 a32904 ((1,3),false) (by decide +kernel) (by decide +kernel) r343)
  · exact Or.inl (branch_weaken a136 a131208 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131208 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a136 a524424 ((2,1),false) (by decide +kernel) (by decide +kernel) r286)
  · exact Or.inl (branch_weaken a136 a2097288 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097288 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a136 a8388744 ((2,3),false) (by decide +kernel) (by decide +kernel) r314)
  · exact Or.inl (branch_weaken a136 a33554568 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a136 a134217864 ((3,1),false) (by decide +kernel) (by decide +kernel) r250)
  · exact Or.inl (branch_weaken a136 a536871048 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871048 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a136 a2147483784 ((3,3),false) (by decide +kernel) (by decide +kernel) r242)
  · exact Or.inl (branch_weaken a136 a8589934728 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a136 a34359738504 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738504) (by decide +kernel) (transport p5_04123 p4_1302 a522 a34359738504 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a136 a137438953608 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a136 a549755814024 ((4,3),false) (by decide +kernel) (by decide +kernel) r231)

def a40 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false)}

def a552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false)}

def a32808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false)}

def a131112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false)}

def a8388648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false)}

def a33554472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false)}

def a2147483688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false)}

def a34359738408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false)}

theorem r460 : RobS (insert first (PHP 5 4)) 3 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a40 a551911719018 (by decide +kernel) r390)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a40 a551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) r390)
  · exact Or.inl (branch_weaken a40 a40 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a40 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) r392)
  · exact Or.inl (branch_weaken a40 a552 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a40 a2088 ((1,1),false) (by decide +kernel) (by decide +kernel) r361)
  · exact Or.inl (branch_weaken a40 a8232 ((1,2),false) (by decide +kernel) (by decide +kernel) r355)
  · exact Or.inl (branch_weaken a40 a32808 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a40 a131112 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131112 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a40 a524328 ((2,1),false) (by decide +kernel) (by decide +kernel) r287)
  · exact Or.inl (branch_weaken a40 a2097192 ((2,2),false) (by decide +kernel) (by decide +kernel) r315)
  · exact Or.inl (branch_weaken a40 a8388648 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388648 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a40 a33554472 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a40 a134217768 ((3,1),false) (by decide +kernel) (by decide +kernel) r251)
  · exact Or.inl (branch_weaken a40 a536870952 ((3,2),false) (by decide +kernel) (by decide +kernel) r261)
  · exact Or.inl (branch_weaken a40 a2147483688 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a40 a8589934632 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a40 a34359738408 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738408) (by decide +kernel) (transport p5_04123 p4_1203 a522 a34359738408 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a40 a137438953512 ((4,2),false) (by decide +kernel) (by decide +kernel) r233)
  · exact Or.inl (branch_weaken a40 a549755813928 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r390))

def a130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false)}

def a2178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false)}

def a8322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false)}

def a524418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false)}

def a2097282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false)}

def a34359738498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false)}

theorem r461 : RobS (insert first (PHP 5 4)) 3 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a130 a137977929882 (by decide +kernel) r391)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a130 a130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a137977929882 ((0,1),false) (by decide +kernel) (by decide +kernel) r391)
  · exact Or.inl (branch_weaken a130 a34494482598 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a130 a130 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a130 a642 ((1,0),false) (by decide +kernel) (by decide +kernel) r363)
  · exact Or.inl (branch_weaken a130 a2178 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a8322 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8322 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a130 a32898 ((1,3),false) (by decide +kernel) (by decide +kernel) r344)
  · exact Or.inl (branch_weaken a130 a131202 ((2,0),false) (by decide +kernel) (by decide +kernel) r321)
  · exact Or.inl (branch_weaken a130 a524418 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524418 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a2097282 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a130 a8388738 ((2,3),false) (by decide +kernel) (by decide +kernel) r318)
  · exact Or.inl (branch_weaken a130 a33554562 ((3,0),false) (by decide +kernel) (by decide +kernel) r260)
  · exact Or.inl (branch_weaken a130 a134217858 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a130 a536871042 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871042 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a130 a2147483778 ((3,3),false) (by decide +kernel) (by decide +kernel) r243)
  · exact Or.inl (branch_weaken a130 a8589934722 ((4,0),false) (by decide +kernel) (by decide +kernel) r237)
  · exact Or.inl (branch_weaken a130 a34359738498 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738498) (by decide +kernel) (transport p5_04123 p4_0312 a8202 a34359738498 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a130 a137438953602 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a130 a549755814018 ((4,3),false) (by decide +kernel) (by decide +kernel) r232)

def a34 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false)}

def a2082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false)}

def a32802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false)}

def a524322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false)}

def a8388642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false)}

def a134217762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false)}

def a2147483682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false)}

def a34359738402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,1),false)}

theorem r462 : RobS (insert first (PHP 5 4)) 3 (↑a34 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34 a551911719018 (by decide +kernel) r390)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34 a34 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34 a551911719018 ((0,1),false) (by decide +kernel) (by decide +kernel) r390)
  · exact Or.inl (branch_weaken a34 a34 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34 a34494482598 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a34 a546 ((1,0),false) (by decide +kernel) (by decide +kernel) r364)
  · exact Or.inl (branch_weaken a34 a2082 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2082 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34 a8226 ((1,2),false) (by decide +kernel) (by decide +kernel) r356)
  · exact Or.inl (branch_weaken a34 a32802 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a34 a131106 ((2,0),false) (by decide +kernel) (by decide +kernel) r322)
  · exact Or.inl (branch_weaken a34 a524322 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524322 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34 a2097186 ((2,2),false) (by decide +kernel) (by decide +kernel) r320)
  · exact Or.inl (branch_weaken a34 a8388642 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a34 a33554466 ((3,0),false) (by decide +kernel) (by decide +kernel) r264)
  · exact Or.inl (branch_weaken a34 a134217762 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34 a536870946 ((3,2),false) (by decide +kernel) (by decide +kernel) r263)
  · exact Or.inl (branch_weaken a34 a2147483682 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a34 a8589934626 ((4,0),false) (by decide +kernel) (by decide +kernel) r238)
  · exact Or.inl (branch_weaken a34 a34359738402 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738402) (by decide +kernel) (transport p5_04123 p4_0213 a8202 a34359738402 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a34 a137438953506 ((4,2),false) (by decide +kernel) (by decide +kernel) r234)
  · exact Or.inl (branch_weaken a34 a549755813922 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r390))

def a10 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false)}

def a32778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false)}

def a2097162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false)}

def a8388618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false)}

def a536870922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false)}

def a2147483658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false)}

def a34359738378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,1),false)}

def a137438953482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,2),false)}

def a549755813898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,3),false)}

theorem r463 : RobS (insert first (PHP 5 4)) 3 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10 a551911719018 (by decide +kernel) r390)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10 a10 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a10 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) r390)
  · exact Or.inl (branch_weaken a10 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) r391)
  · exact Or.inl (branch_weaken a10 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) r365)
  · exact Or.inl (branch_weaken a10 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) r362)
  · exact Or.inl (branch_weaken a10 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a10 a32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a10 a131082 ((2,0),false) (by decide +kernel) (by decide +kernel) r316)
  · exact Or.inl (branch_weaken a10 a524298 ((2,1),false) (by decide +kernel) (by decide +kernel) r288)
  · exact Or.inl (branch_weaken a10 a2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a10 a8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a10 a33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) r262)
  · exact Or.inl (branch_weaken a10 a134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) r252)
  · exact Or.inl (branch_weaken a10 a536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a10 a2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a10 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) r239)
  · exact Or.inl (branch_weaken a10 a34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738378) (by decide +kernel) (transport p5_04123 p4_1023 a522 a34359738378 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a10 a137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a10 a549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r390))

#print axioms r463

end RUPResearch.KernelDominance7
