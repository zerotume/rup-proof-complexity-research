import KernelDominance6Node16

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a549892128768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,3),false)}

def a549892128776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892129280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892130816 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892136960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892161536 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892259840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892653056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549925683200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a558482063360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,0),false),((4,3),false)}

theorem r272 : RobS (insert first (PHP 5 4)) 2 (↑a549892128768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549892128768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549892128768 a549892128770 (by decide +kernel) r52)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549892128768 a549892128770 ((0,0),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a549892128768 a549892128776 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128776 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549892128768 a549892128800 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128800 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892128896 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128896 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892129280 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549892128770 a549892129280 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a549892128768 a549892130816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892130816 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549892128768 a549892136960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892136960 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34102 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892161536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892161536 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23104 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892259840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892259840 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892653056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892653056 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892128768 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128768 a549900517376 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549900517376 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549892128768 a549925683200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549925683200 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892128768 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128768 a550428999680 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550428999680 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a552039612416 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552039612416 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a558482063360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558482063360 a713101412360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713101412360) (by decide +kernel) (transport p5_42013 p4_2031 a551911719530 a713101412360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a584251867136 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584251867136 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549892128768 a687331082240 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687331082240 a713101412360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713101412360) (by decide +kernel) (transport p5_42013 p4_2031 a551911719530 a713101412360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892128768 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a550293209088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,3),false)}

def a550293209096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293211136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293217280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293241856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293340160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550295306240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a550326763520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a558883143680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r273 : RobS (insert first (PHP 5 4)) 2 (↑a550293209088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550293209088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550293209088 a550293209090 (by decide +kernel) r53)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550293209088 a550293209090 ((0,0),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a550293209088 a550293209096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209096 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a550293209088 a550293209120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209120 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a550293209088 a550293209216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209216 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293209600 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550293209090 a550293209600 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a550293209088 a550293211136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293211136 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a550293209088 a550293217280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293217280 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a550293209088 a550293241856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293241856 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23104 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293340160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293340160 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293209088 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209088 a550295306240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550295306240 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550301597696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301597696 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a550293209088 a550326763520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326763520 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550427426816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550427426816 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293209088 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209088 a552440692736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440692736 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a558883143680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558883143680 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a584652947456 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652947456 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a687732162560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687732162560 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a550293209088 a550293209088 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549791465472 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,3),false)}

def a549791465474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791467520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791473664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791498240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791596544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791989760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a584151203840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,1),false),((4,3),false)}

theorem r274 : RobS (insert first (PHP 5 4)) 2 (↑a549791465472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549791465472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549791465472 a549791465474 (by decide +kernel) (cube_mono a549791465474 a558390379010 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549791465472 a549791465474 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465474 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549791465472 a549791465480 ((0,1),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a549791465472 a549791465504 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465504 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791465600 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465600 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791465984 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465984 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549791465472 a549791467520 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549791465480 a549791467520 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a549791465472 a549791473664 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791473664 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34102 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791498240 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791498240 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23104 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791596544 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791596544 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791989760 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791989760 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791465472 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465472 a549799854080 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549799854080 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549791465472 a549791465472 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465472 a549925683200 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549925683200 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a550328336384 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550328336384 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a551938949120 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551938949120 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a558381400064 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558381400064 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549791465472 a584151203840 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584151203840 a725885256194 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a549791465472 a687230418944 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687230418944 a725885256194 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a549791465472 a549791465472 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789892608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,3),false)}

def a549789892610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789893120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789894656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789900800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789925376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false),((4,3),false)}

def a549790023680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a687228846080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r275 : RobS (insert first (PHP 5 4)) 2 (↑a549789892608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549789892608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789892608 a549789892610 (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789892608 a549789892610 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549789892608 a549789892616 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892616 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a549789892608 a549789892640 ((0,2),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a549789892608 a549789892736 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892736 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789893120 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789893120 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549789892608 a549789894656 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789894656 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a549789892608 a549789900800 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549789892640 a549789900800 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a549789892608 a549789925376 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789925376 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23104 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549790023680 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549790023680 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892608 a549791989760 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791989760 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549798281216 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549798281216 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892608 a549924110336 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549924110336 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a550326763520 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326763520 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a551937376256 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551937376256 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a558379827200 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379827200 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549789892608 a584149630976 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149630976 a725883683330 (by decide +kernel) r98))
  · exact Or.inl (branch_weaken a549789892608 a687228846080 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228846080 a725883683330 (by decide +kernel) r98))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2181169152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false)}

def a2181169154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181169160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181169184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181169280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181169664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181171200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181177344 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181201920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181693440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,3),false)}

def a2183266304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,3),false)}

theorem r276 : RobS (insert first (PHP 5 4)) 2 (↑a2181169152 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2181169152 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181169152 a2181169154 (by decide +kernel) (cube_mono a2181169154 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181169152 a2181169154 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169154 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2181169152 a2181169160 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169160 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181169152 a2181169184 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169184 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181169152 a2181169280 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169280 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181169152 a2181169664 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169664 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181169152 a2181171200 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181171200 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2181169152 a2181177344 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181177344 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2181169152 a2181201920 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181201920 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a2181693440 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181693440 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181169152 a2183266304 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183266304 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181169152 a2189557760 ((2,3),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a140024881184 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181169152 a37145413640 ((3,2),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a2181169152 a2181169152 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181169152 a10771103744 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771103744 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181169152 a36540907520 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540907520 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a2181169152 a139620122624 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620122624 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181169152 a551936983040 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936983040 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8726249472 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,0),false)}

def a8726249474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726251520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726257664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726282240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726773760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,0),false)}

theorem r277 : RobS (insert first (PHP 5 4)) 2 (↑a8726249472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8726249472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8726249472 a8726249474 (by decide +kernel) (cube_mono a8726249474 a8768782850 (by decide +kernel) r112))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8726249472 a8726249474 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249474 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8726249472 a8726249480 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249480 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8726249472 a8726249504 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249504 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a8726249600 ((0,3),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a8726249472 a8726249984 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249984 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8726249472 a8726251520 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726251520 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8726249472 a8726257664 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726257664 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34102 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a8726282240 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8726249600 a8726282240 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a8726249472 a8726380544 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726380544 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8726249472 a8726773760 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726773760 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8726249472 a8726249472 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249472 a8734638080 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8734638080 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8726249472 a8759803904 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8759803904 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8726249472 a8726249472 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249472 a9263120384 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9263120384 a11427512834 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a8726249472 a10873733120 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10873733120 a11427512834 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a8726249472 a8726249472 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249472 a43085987840 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43085987840 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8726249472 a146165202944 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146165202944 a713101412360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713101412360) (by decide +kernel) (transport p5_42013 p4_2031 a551911719530 a713101412360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a558482063360 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558482063360 a713101412360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713101412360) (by decide +kernel) (transport p5_42013 p4_2031 a551911719530 a713101412360 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34395389952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,1),false)}

def a34395389954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395389960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395389984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395390464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395392000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395398144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395422720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395521024 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,1),false)}

theorem r278 : RobS (insert first (PHP 5 4)) 2 (↑a34395389952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34395389952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34395389952 a34395389954 (by decide +kernel) (cube_mono a34395389954 a42994303490 (by decide +kernel) r100))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34395389952 a34395389954 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395389954 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34395389952 a34395389960 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395389960 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34395389952 a34395389984 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395389984 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34395389952 a34395390080 ((0,3),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a34395389952 a34395390464 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395390464 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34395389952 a34395392000 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395392000 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34395389952 a34395398144 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395398144 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34102 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34395389952 a34395422720 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34395390080 a34395422720 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a34395389952 a34395521024 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395521024 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34395389952 a34395914240 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395914240 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34395389952 a34395389952 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34395389952 a34403778560 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34403778560 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34395389952 a34395389952 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34395389952 a34529607680 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34529607680 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a34395389952 a34932260864 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34932260864 a37147379720 (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a34395389952 a36542873600 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36542873600 a37147379720 (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a34395389952 a42985324544 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42985324544 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34395389952 a34395389952 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34395389952 a171834343424 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171834343424 a725885256194 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a34395389952 a584151203840 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584151203840 a725885256194 (by decide +kernel) r93))

def a550292815872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,3),false)}

def a550292815874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292815904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292816000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292816384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292817920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292824064 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292848640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,2),false),((4,3),false)}

def a550294913024 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,3),false)}

def a550326370304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,3),false)}

def a550427033600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a584652554240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,1),false),((4,3),false)}

theorem r279 : RobS (insert first (PHP 5 4)) 2 (↑a550292815872 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550292815872 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292815872 a550292815874 (by decide +kernel) (cube_mono a550292815874 a561181229570 (by decide +kernel) r81))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292815872 a550292815874 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292815874 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a550292815872 a550292815880 ((0,1),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a550292815872 a550292815904 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292815904 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a550292815872 a550292816000 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292816000 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550292816384 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292816384 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a550292815872 a550292817920 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550292815880 a550292817920 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a550292815872 a550292824064 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292824064 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a550292815872 a550292848640 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292848640 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23104 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550292815872 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815872 a550293340160 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293340160 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550294913024 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294913024 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550301204480 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301204480 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a550292815872 a550326370304 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326370304 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550427033600 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550427033600 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550292815872 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815872 a552440299520 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440299520 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a558882750464 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882750464 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a584652554240 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652554240 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a687731769344 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731769344 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a550292815872 a550292815872 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a9127329792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false)}

def a9127329794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127330304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127331840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127337984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127362560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9129426944 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,0),false)}

theorem r280 : RobS (insert first (PHP 5 4)) 2 (↑a9127329792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9127329792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9127329792 a9127329794 (by decide +kernel) (cube_mono a9127329794 a9171436034 (by decide +kernel) r111))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9127329792 a9127329794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329794 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9127329792 a9127329800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329800 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a9127329792 a9127329824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329824 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9127329792 a9127329920 ((0,3),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a9127329792 a9127330304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127330304 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9127329792 a9127331840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127331840 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a9127329792 a9127337984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127337984 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9127329792 a9127362560 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9127329920 a9127362560 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a9127329792 a9127460864 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127460864 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9127329792 a9127329792 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329792 a9129426944 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9129426944 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9127329792 a9135718400 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135718400 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9127329792 a9160884224 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160884224 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a9127329792 a9261547520 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261547520 a11425939970 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a9127329792 a9127329792 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329792 a11274813440 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274813440 a11425939970 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a9127329792 a9127329792 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329792 a43487068160 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43487068160 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9127329792 a146566283264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146566283264 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a9127329792 a558883143680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558883143680 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34896740352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,1),false)}

def a34896740354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896740360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896740384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896740864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896742400 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896748544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896773120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a34898837504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,1),false)}

def a34930294784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,1),false)}

theorem r281 : RobS (insert first (PHP 5 4)) 2 (↑a34896740352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34896740352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34896740352 a34896740354 (by decide +kernel) (cube_mono a34896740354 a45785154050 (by decide +kernel) r85))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34896740352 a34896740354 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896740354 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a34896740352 a34896740360 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896740360 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a34896740352 a34896740384 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896740384 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34896740352 a34896740480 ((0,3),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a34896740352 a34896740864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896740864 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a34896740352 a34896742400 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896742400 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a34896740352 a34896748544 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896748544 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34896740352 a34896773120 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34896740480 a34896773120 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a34896740352 a34896740352 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896740352 a34897264640 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897264640 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34896740352 a34898837504 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898837504 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a34896740352 a34905128960 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34905128960 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34896740352 a34930294784 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930294784 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a34896740352 a35030958080 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030958080 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a34896740352 a34896740352 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896740352 a37044224000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044224000 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a34896740352 a43486674944 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486674944 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34896740352 a34896740352 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896740352 a172335693824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335693824 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34896740352 a584652554240 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652554240 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137473032192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,2),false)}

def a137473032194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473034240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473040384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473064960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473163264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,2),false)}

theorem r282 : RobS (insert first (PHP 5 4)) 2 (↑a137473032192 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137473032192 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137473032192 a137473032194 (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) r97))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137473032192 a137473032194 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137473032192 a137473032200 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032200 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a137473032192 a137473032224 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032224 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137473032192 a137473032320 ((0,3),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a137473032192 a137473032704 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032704 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137473032192 a137473034240 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473034240 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a137473032192 a137473040384 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473040384 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137473032192 a137473064960 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137473032320 a137473064960 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a137473032192 a137473163264 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473163264 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a137475129344 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137475129344 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137473032192 a137481420800 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481420800 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a137607249920 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137607249920 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a138009903104 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009903104 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137473032192 a139620515840 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620515840 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a146062966784 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062966784 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137473032192 a171832770560 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832770560 a725883683330 (by decide +kernel) r98))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a687228846080 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228846080 a725883683330 (by decide +kernel) r98))

def a570556416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false)}

def a570556418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false),((3,2),false)}

def a570556424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,2),false)}

def a570556448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,2),false)}

def a570556544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,2),false)}

def a570556928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false),((3,2),false)}

def a570558464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false),((3,2),false)}

def a570564608 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false),((3,2),false)}

def a570589184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false),((3,2),false)}

def a571080704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,2),false)}

def a578945024 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,2),false)}

theorem r283 : RobS (insert first (PHP 5 4)) 2 (↑a570556416 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a570556416 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570556416 a570556418 (by decide +kernel) (cube_mono a570556418 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570556416 a570556418 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556418 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a570556416 a570556424 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556424 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570556416 a570556448 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556448 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570556416 a570556544 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556544 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570556416 a570556928 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556928 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570556416 a570558464 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570558464 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a570556416 a570564608 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570564608 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a570556416 a570589184 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570589184 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a570556416 a570556416 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570556416 a571080704 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a571080704 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a570556416 a572653568 ((2,2),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a570556416 a578945024 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a578945024 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a570556416 a570556416 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570556416 a551542751360 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570556416 a570556416 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570556416 a37145413640 ((3,3),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a570556416 a9160491008 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160491008 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a570556416 a34930294784 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930294784 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a570556416 a138009509888 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009509888 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a570556416 a550326370304 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326370304 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a167903232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false)}

def a167903234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false),((3,1),false)}

def a167903240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a167903264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,1),false)}

def a167903360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,1),false)}

def a167903744 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,0),false),((3,1),false)}

def a167905280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a167911424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,0),false),((3,1),false)}

def a167936000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,0),false),((3,1),false)}

def a170000384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,1),false)}

def a176291840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,1),false)}

def a137606856704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923717120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r284 : RobS (insert first (PHP 5 4)) 2 (↑a167903232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167903232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167903232 a167903234 (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167903232 a167903234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a167903232 a167903240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903240 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167903232 a167903264 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903264 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167903232 a167903360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903360 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167903232 a167903744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903744 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167903232 a167905280 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167905280 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a167903232 a167911424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167911424 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a167903232 a167936000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167936000 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a167903232 a167903232 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a168427520 ((2,1),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a167903232 a170000384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a170000384 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a167903232 a176291840 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176291840 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a167903232 a167903232 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a167903232 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167903232 a551542751360 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167903232 a140024881184 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167903232 a8757837824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757837824 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a167903232 a34527641600 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527641600 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a167903232 a137606856704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606856704 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167903232 a549923717120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923717120 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549890162688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,3),false)}

def a549890162690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890163200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890164736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890170880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890195456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890686976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a687329116160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r285 : RobS (insert first (PHP 5 4)) 2 (↑a549890162688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890162688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890162688 a549890162690 (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) r81))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890162688 a549890162690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a549890162688 a549890162696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162696 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890162688 a549890162720 ((0,2),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a549890162688 a549890162816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890163200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890163200 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a549890162688 a549890164736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890164736 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890162688 a549890170880 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549890162720 a549890170880 (by decide +kernel) (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a549890162688 a549890195456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890195456 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23104 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162688 a549890686976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890686976 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549892259840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892259840 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549898551296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898551296 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890162688 a549923717120 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923717120 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162688 a550427033600 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550427033600 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a552037646336 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037646336 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a558480097280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558480097280 a713099446280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a584249901056 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249901056 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890162688 a687329116160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687329116160 a713099446280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137573302272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false)}

def a137573302274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573304320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573310464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573335040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573826560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,2),false)}

theorem r286 : RobS (insert first (PHP 5 4)) 2 (↑a137573302272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573302272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573302272 a137573302274 (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) r84))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573302272 a137573302274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a137573302272 a137573302280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302280 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137573302272 a137573302304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302304 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137573302272 a137573302400 ((0,3),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a137573302272 a137573302784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302784 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a137573302272 a137573304320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573304320 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137573302272 a137573310464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573310464 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137573302272 a137573335040 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573302400 a137573335040 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a137573826560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573826560 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137573302272 a137575399424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575399424 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137573302272 a137581690880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581690880 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137573302272 a137606856704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606856704 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a138110173184 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110173184 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137573302272 a139720785920 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720785920 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a146163236864 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163236864 a713099446280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a171933040640 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171933040640 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a687329116160 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687329116160 a713099446280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2157969408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false)}

def a2157969410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157969416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157969440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157969536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157969920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157971456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157977600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((3,3),false)}

def a2158002176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((3,3),false)}

theorem r287 : RobS (insert first (PHP 5 4)) 2 (↑a2157969408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2157969408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2157969408 a2157969410 (by decide +kernel) (cube_mono a2157969410 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2157969408 a2157969410 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969410 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2157969408 a2157969416 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969416 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2157969408 a2157969440 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969440 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2157969408 a2157969536 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969536 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a2157969408 a2157969920 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969920 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a2157969408 a2157971456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157971456 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a2157969408 a2157977600 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157977600 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a2157969408 a2158002176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2158002176 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2157969408 a36652320776 ((2,0),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a2157969408 a10782048770 ((2,1),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a2157969408 a2157969408 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2157969408 a2157969408 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2157969408 a2191523840 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2191523840 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2157969408 a2292187136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2292187136 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2157969408 a2694840320 ((3,2),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a2157969408 a2157969408 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2157969408 a10747904000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10747904000 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2157969408 a36517707776 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36517707776 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2157969408 a139596922880 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139596922880 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2157969408 a551913783296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551913783296 a551913816170 (by decide +kernel) r157))

#print axioms r287

end RUPResearch.KernelDominance6
