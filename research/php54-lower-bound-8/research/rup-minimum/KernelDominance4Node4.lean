import KernelDominance4Node3

namespace RUPResearch.KernelDominance4

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false)}

def a2082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false)}

def a10242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false)}

def a133122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false)}

def a526338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false)}

def a2147485698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false)}

theorem r64 : RobS (insert first (PHP 5 4)) 3 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2050 a2058 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a522 a2058 (by decide +kernel) (by decide +kernel) r38))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2050 a2050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a2058 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a522 a2058 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a2050 a2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2082 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a2050 a2050 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a10242 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10242 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a526338 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a2050 a8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a2050 a33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a2050 a2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a2147485698) (by decide +kernel) (transport p5_01324 p4_0132 a2099202 a2147485698 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2050 a8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740418 a34494482598 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977929882 a34494482598 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2050 a137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a2050 a549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) r36)

def a549755813888 : Finset (Literal (Fin 5 × Fin 4)) := {((4,3),false)}

def a549755813896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,3),false)}

def a549755813920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,3),false)}

def a549755814400 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,3),false)}

def a549755815936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,3),false)}

def a549755822080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,3),false)}

def a549755846656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,3),false)}

def a549755944960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,3),false)}

def a549756338176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,3),false)}

def a549757911040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,3),false)}

def a549764202496 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,3),false)}

def a549890031616 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,3),false)}

def a550292684800 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,3),false)}

def a551903297536 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,3),false)}

def a584115552256 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false),((4,3),false)}

def a687194767360 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false),((4,3),false)}

theorem r65 : RobS (insert first (PHP 5 4)) 4 (↑a549755813888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a549755813888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813888 a549755813890 (by decide +kernel) r53)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813888 a549755813890 ((0,0),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a549755813888 a549755813896 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a549755813890 a549755813896 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a549755813888 a549755813920 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a549755813890 a549755813920 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a549755813888 a549755814016 ((0,3),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a549755813888 a549755814400 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755813890 a549755814400 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a549755813888 a549755815936 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a549755813890 a549755815936 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a549755813888 a549755822080 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a549755813890 a549755822080 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a549755813888 a549755846656 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755814016 a549755846656 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549755813888 a549755944960 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a549755813890 a549755944960 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a549755813888 a549756338176 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a549755813890 a549756338176 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a549755813888 a549757911040 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a549755813890 a549757911040 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a549755813888 a549764202496 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a549755814016 a549764202496 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549755813888 a549789368320 ((3,0),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a549755813888 a549890031616 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a549789368320 a549890031616 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a549755813888 a550292684800 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a549789368320 a550292684800 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a549755813888 a551903297536 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 3 (↑a551903297536) (by decide +kernel) (transport p5_34012 p4_3012 a514 a551903297536 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a549755813888 a558345748480 ((4,0),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a549755813888 a584115552256 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a558345748480 a584115552256 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a549755813888 a687194767360 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a558345748480 a687194767360 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a549755813888 a549755813888 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8589934592 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false)}

def a8589934600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false)}

def a8589934624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false)}

def a8589935104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false)}

def a8589936640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false)}

def a8589942784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false)}

def a8589967360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false)}

def a8590065664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false)}

def a8590458880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false)}

def a8592031744 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false)}

def a8598323200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false)}

def a8724152320 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false)}

def a9126805504 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false)}

def a10737418240 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false)}

def a146028888064 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false),((4,2),false)}

theorem r66 : RobS (insert first (PHP 5 4)) 4 (↑a8589934592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8589934592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934592 a8589934594 (by decide +kernel) r54)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934592 a8589934594 ((0,0),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a8589934592 a8589934600 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a34359738370 a8589934600 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8589934592 a8589934624 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a34359738370 a8589934624 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8589934592 a8589934720 ((0,3),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a8589934592 a8589935104 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934594 a8589935104 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a8589934592 a8589936640 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a34359738370 a8589936640 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8589934592 a8589942784 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a34359738370 a8589942784 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8589934592 a8589967360 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934720 a8589967360 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8589934592 a8590065664 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8589934594 a8590065664 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a8589934592 a8590458880 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a34359738370 a8590458880 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8589934592 a8592031744 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a34359738370 a8592031744 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8589934592 a8598323200 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8589934720 a8598323200 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8589934592 a8623489024 ((3,0),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a8589934592 a8724152320 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a34393292800 a8724152320 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589934592 a9126805504 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a34393292800 a9126805504 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a8589934592 a10737418240 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 3 (↑a10737418240) (by decide +kernel) (transport p5_43012 p4_0312 a2050 a10737418240 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a8589934592 a8589934592 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934592 a42949672960 ((4,1),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a8589934592 a146028888064 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a42949672960 a146028888064 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a8589934592 a558345748480 ((4,3),false) (by decide +kernel) (by decide +kernel) r45)

def a33554432 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false)}

def a33554440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false)}

def a33554464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false)}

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

theorem r67 : RobS (insert first (PHP 5 4)) 4 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554432 a33554434 (by decide +kernel) r58)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554432 a33554434 ((0,0),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a33554432 a33554440 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a134217730 a33554440 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a33554432 a33554464 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a134217730 a33554464 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a33554432 a33554560 ((0,3),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a33554432 a33554944 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554434 a33554944 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a33554432 a33556480 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a134217730 a33556480 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a33554432 a33562624 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a134217730 a33562624 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a33554432 a33587200 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554560 a33587200 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a33554432 a33685504 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a33554434 a33685504 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a33554432 a34078720 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a134217730 a34078720 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a33554432 a35651584 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a134217730 a35651584 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a33554432 a41943040 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a33554560 a41943040 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a33554432 a33554432 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554432 a167772160 ((3,1),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a33554432 a570425344 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a167772160 a570425344 (by decide +kernel) (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a33554432 a2181038080 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 3 (↑a2181038080) (by decide +kernel) (transport p5_30124 p4_0312 a10 a2181038080 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a33554432 a8623489024 ((4,0),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a33554432 a34393292800 ((4,1),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a33554432 a137472507904 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34393292800 a137472507904 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a33554432 a549789368320 ((4,3),false) (by decide +kernel) (by decide +kernel) r48)

def a128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false)}

def a136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false)}

def a160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false)}

def a640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false)}

def a2176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false)}

def a8320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false)}

def a131200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false)}

def a524416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false)}

def a2097280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false)}

def a8388736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false)}

def a134217856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false)}

def a536871040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false)}

def a2147483776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false)}

def a34359738496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false)}

def a137438953600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,2),false)}

theorem r68 : RobS (insert first (PHP 5 4)) 4 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a128 a130 (by decide +kernel) r56)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a128 a130 ((0,0),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a128 a136 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a130 a136 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a128 a160 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a130 a160 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a128 a128 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a128 a640 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32770 a640 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a128 a2176 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a32770 a2176 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a128 a8320 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a32770 a8320 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a128 a32896 ((1,3),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a128 a131200 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a32770 a131200 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a128 a524416 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a32770 a524416 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a128 a2097280 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a32770 a2097280 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a128 a8388736 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32896 a8388736 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a128 a33554560 ((3,0),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a128 a134217856 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a33554560 a134217856 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a128 a536871040 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a33554560 a536871040 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a128 a2147483776 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 3 (↑a2147483776) (by decide +kernel) (transport p5_03124 p4_3012 a514 a2147483776 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a128 a8589934720 ((4,0),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a128 a34359738496 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a8589934720 a34359738496 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a128 a137438953600 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a8589934720 a137438953600 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a128 a549755814016 ((4,3),false) (by decide +kernel) (by decide +kernel) r51)

def a2 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false)}

def a34 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false)}

def a8194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false)}

def a131074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false)}

def a524290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false)}

def a2097154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false)}

def a8388610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false)}

def a536870914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false)}

def a2147483650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false)}

def a137438953474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false)}

theorem r69 : RobS (insert first (PHP 5 4)) 4 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2 a10 (by decide +kernel) r57)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2 a2 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a2 a34 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a10 a34 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a2 a130 ((0,3),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a2 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a2 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a2 a8194 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2050 a8194 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a2 a32770 ((1,3),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a2 a131074 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a514 a131074 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a2 a524290 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2050 a524290 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a2 a2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a2050 a2097154 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a2 a8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32770 a8388610 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a2 a33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a2 a134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a2 a536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134217730 a536870914 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a2 a2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 3 (↑a2147483650) (by decide +kernel) (transport p5_03124 p4_0312 a2050 a2147483650 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a2 a34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a2 a137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359738370 a137438953474 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a2 a549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) r53)

def a0 : Finset (Literal (Fin 5 × Fin 4)) := ∅

def a8 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false)}

def a32 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false)}

def a512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false)}

def a2048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false)}

def a8192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false)}

def a32768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false)}

def a131072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false)}

def a524288 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false)}

def a2097152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false)}

def a8388608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false)}

def a134217728 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false)}

def a536870912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false)}

def a2147483648 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false)}

def a34359738368 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false)}

def a137438953472 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false)}

theorem r70 : RobS (insert first (PHP 5 4)) 5 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 4 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a0 a2 (by decide +kernel) r69)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a0 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a0 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a2 a8 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a0 a32 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a2 a32 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a0 a128 ((0,3),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a0 a512 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2 a512 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a0 a2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a2 a2048 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a0 a8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a2 a8192 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a0 a32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a128 a32768 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a0 a131072 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2 a131072 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a0 a524288 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a2 a524288 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a0 a2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a2 a2097152 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a0 a8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a128 a8388608 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a0 a33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a0 a134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a33554432 a134217728 (by decide +kernel) (by decide +kernel) r67))
  · exact Or.inl (branch_weaken a0 a536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a33554432 a536870912 (by decide +kernel) (by decide +kernel) r67))
  · exact Or.inl (branch_weaken a0 a2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 4 (↑a2147483648) (by decide +kernel) (transport p5_30124 p4_3012 a2 a2147483648 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a0 a34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a8589934592 a34359738368 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a0 a137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a8589934592 a137438953472 (by decide +kernel) (by decide +kernel) r66))
  · exact Or.inl (branch_weaken a0 a549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) r65)

#print axioms r70

end RUPResearch.KernelDominance4
