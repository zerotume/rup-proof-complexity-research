import KernelDominance7Node12

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a139586568192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,2),false)}

def a139586568194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586570240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586576384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586600960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139720785920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a173946306560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r208 : RobS (insert first (PHP 5 4)) 2 (↑a139586568192 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586568192 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586568192 a139586568194 (by decide +kernel) (cube_mono a139586568194 a148864369154 (by decide +kernel) r75))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586568192 a139586568194 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568194 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a139586568192 a139586568200 ((0,1),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a139586568192 a139586568224 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568224 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586568192 a139586568320 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568320 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139586568704 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568704 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a139586568192 a139586570240 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586568200 a139586570240 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a139586568192 a139586576384 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586576384 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586568192 a139586600960 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586600960 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24103 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139586568192 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568192 a139587092480 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139587092480 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586568192 a139588665344 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588665344 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139594956800 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594956800 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586568192 a139620122624 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620122624 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139720785920 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720785920 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a140123439104 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123439104 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586568192 a139586568192 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568192 a148176502784 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176502784 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a173946306560 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a173946306560) (by decide +kernel) (transport p5_42301 p4_1203 a8396810 a173946306560 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a139586568192 a139586568192 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568192 a689342382080 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342382080 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a10737942528 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false)}

def a10737942530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737943040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737944576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737950720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737975296 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false),((4,0),false)}

def a11274813440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45097680896 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r209 : RobS (insert first (PHP 5 4)) 2 (↑a10737942528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10737942528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737942528 a10737942530 (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r83))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737942528 a10737942530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10737942528 a10737942536 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942536 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10737942560 ((0,2),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a10737942528 a10737942656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942656 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10737943040 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737943040 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10737942528 a10737944576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737944576 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34102 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10737950720 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10737942560 a10737950720 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a10737942528 a10737975296 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737975296 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24103 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10738073600 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10738073600 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a10740039680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10740039680 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10746331136 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10746331136 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10737942528 a10771496960 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771496960 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10737942528 a10872160256 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10872160256 a11425939970 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a10737942528 a11274813440 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274813440 a11425939970 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a45097680896 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45097680896) (by decide +kernel) (transport p5_42301 p4_1032 a2097674 a45097680896 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a10737942528 a148176896000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176896000 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a560493756416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493756416 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549892128768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,3),false)}

def a549892128776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892129280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892130816 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892136960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892161536 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892259840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549925683200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a558482063360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,0),false),((4,3),false)}

def a584251867136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,1),false),((4,3),false)}

theorem r210 : RobS (insert first (PHP 5 4)) 2 (↑a549892128768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549892128768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549892128768 a549892128770 (by decide +kernel) r44)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549892128768 a549892128770 ((0,0),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a549892128768 a549892128776 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128776 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892128800 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128800 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892128896 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128896 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892129280 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549892128770 a549892129280 (by decide +kernel) (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a549892128768 a549892130816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892130816 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24103 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892136960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892136960 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34102 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892161536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892161536 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23104 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892259840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892259840 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892653056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892653056 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892128768 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128768 a549900517376 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549900517376 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549925683200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549925683200 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a549892128768 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128768 a550428999680 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550428999680 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a552039612416 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552039612416 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549892128768 a558482063360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558482063360 a713101412360 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a549892128768 a584251867136 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584251867136) (by decide +kernel) (transport p5_43201 p4_1320 a2097674 a584251867136 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549892128768 a687331082240 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687331082240 a713101412360 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a549892128768 a549892128768 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549890162688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,3),false)}

def a549890162690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890163200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890164736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890170880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890195456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a550427033600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a584249901056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a687329116160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r211 : RobS (insert first (PHP 5 4)) 2 (↑a549890162688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890162688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890162688 a549890162690 (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) r72))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890162688 a549890162690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549890162688 a549890162696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162696 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162720 ((0,2),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a549890162688 a549890162816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890163200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890163200 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549890162688 a549890164736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890164736 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24103 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890170880 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549890162720 a549890170880 (by decide +kernel) (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a549890162688 a549890195456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890195456 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23104 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162688 a549890686976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890686976 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549892259840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892259840 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549898551296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898551296 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549923717120 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923717120 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162688 a550427033600 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550427033600 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a552037646336 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037646336 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a558480097280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558480097280 a713099446280 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a549890162688 a584249901056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584249901056) (by decide +kernel) (transport p5_43201 p4_1302 a2097674 a584249901056 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890162688 a687329116160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687329116160 a713099446280 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549791465472 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,3),false)}

def a549791465474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791467520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791473664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791498240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a584151203840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,1),false),((4,3),false)}

theorem r212 : RobS (insert first (PHP 5 4)) 2 (↑a549791465472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549791465472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549791465472 a549791465474 (by decide +kernel) (cube_mono a549791465474 a558390379010 (by decide +kernel) r89))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549791465472 a549791465474 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465474 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549791465472 a549791465480 ((0,1),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a549791465472 a549791465504 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465504 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791465600 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465600 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791465984 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465984 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549791465472 a549791467520 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549791465480 a549791467520 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a549791465472 a549791473664 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791473664 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34102 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791498240 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791498240 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23104 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791596544 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791596544 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791989760 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791989760 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791465472 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465472 a549799854080 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549799854080 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549791465472 a549791465472 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465472 a549925683200 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549925683200 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a550328336384 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550328336384 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a551938949120 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551938949120 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a558381400064 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558381400064 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549791465472 a584151203840 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584151203840) (by decide +kernel) (transport p5_43201 p4_1302 a8396810 a584151203840 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549791465472 a687230418944 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687230418944 a725885256194 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725885256194) (by decide +kernel) (transport p5_42013 p4_2130 a551911719530 a725885256194 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549791465472 a549791465472 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a550292815872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,3),false)}

def a550292815874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292815904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292816000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292816384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292817920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292824064 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292848640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,2),false),((4,3),false)}

def a584652554240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,1),false),((4,3),false)}

theorem r213 : RobS (insert first (PHP 5 4)) 2 (↑a550292815872 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550292815872 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292815872 a550292815874 (by decide +kernel) (cube_mono a550292815874 a561181229570 (by decide +kernel) r72))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292815872 a550292815874 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292815874 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a550292815872 a550292815880 ((0,1),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a550292815872 a550292815904 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292815904 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550292815872 a550292816000 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292816000 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550292816384 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292816384 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a550292815872 a550292817920 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550292815880 a550292817920 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a550292815872 a550292824064 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292824064 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550292815872 a550292848640 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292848640 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23104 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550292815872 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815872 a550293340160 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293340160 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550294913024 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294913024 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550301204480 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301204480 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550292815872 a550326370304 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326370304 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550427033600 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550427033600 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a550292815872 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815872 a552440299520 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440299520 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a558882750464 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882750464 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292815872 a584652554240 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584652554240) (by decide +kernel) (transport p5_42301 p4_1302 a8396810 a584652554240 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a550292815872 a687731769344 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731769344 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550292815872 a550292815872 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137473032192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,2),false)}

def a137473032194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473034240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473040384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473064960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a171832770560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false),((4,2),false)}

theorem r214 : RobS (insert first (PHP 5 4)) 2 (↑a137473032192 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137473032192 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137473032192 a137473032194 (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) r90))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137473032192 a137473032194 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137473032192 a137473032200 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032200 a174584236040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34012 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a137473032224 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032224 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137473032192 a137473032320 ((0,3),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a137473032192 a137473032704 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032704 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137473032192 a137473034240 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473034240 a174584236040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34102 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a137473040384 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473040384 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137473032192 a137473064960 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137473032320 a137473064960 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a137473032192 a137473163264 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473163264 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a137475129344 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137475129344 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137473032192 a137481420800 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481420800 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a137607249920 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137607249920 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a138009903104 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009903104 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137473032192 a139620515840 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620515840 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a146062966784 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062966784 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137473032192 a171832770560 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171832770560) (by decide +kernel) (transport p5_42301 p4_1203 a2097674 a171832770560 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a687228846080 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228846080 a725883683330 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883683330) (by decide +kernel) (transport p5_42013 p4_1230 a551911719530 a725883683330 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a9127329792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false)}

def a9127329794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127330304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127331840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127337984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127362560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a43487068160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false),((4,1),false)}

theorem r215 : RobS (insert first (PHP 5 4)) 2 (↑a9127329792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9127329792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9127329792 a9127329794 (by decide +kernel) (cube_mono a9127329794 a9171436034 (by decide +kernel) r84))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9127329792 a9127329794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329794 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9127329792 a9127329800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329800 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9127329792 a9127329824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329824 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9127329792 a9127329920 ((0,3),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a9127329792 a9127330304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127330304 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9127329792 a9127331840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127331840 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34102 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9127329792 a9127337984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127337984 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9127329792 a9127362560 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9127329920 a9127362560 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a9127329792 a9127460864 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127460864 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9127329792 a9127329792 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329792 a9129426944 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9129426944 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9127329792 a9135718400 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135718400 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9127329792 a9160884224 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160884224 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9127329792 a9261547520 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261547520 a11425939970 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a9127329792 a9127329792 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329792 a11274813440 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274813440 a11425939970 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a9127329792 a9127329792 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329792 a43487068160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43487068160) (by decide +kernel) (transport p5_42301 p4_1023 a2097674 a43487068160 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a9127329792 a146566283264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146566283264 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9127329792 a558883143680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558883143680 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8726249472 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,0),false)}

def a8726249474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726251520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726257664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726282240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a43085987840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,0),false),((4,1),false)}

theorem r216 : RobS (insert first (PHP 5 4)) 2 (↑a8726249472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8726249472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8726249472 a8726249474 (by decide +kernel) (cube_mono a8726249474 a8768782850 (by decide +kernel) r80))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8726249472 a8726249474 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249474 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8726249472 a8726249480 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249480 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a8726249504 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249504 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a8726249600 ((0,3),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a8726249472 a8726249984 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249984 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8726249472 a8726251520 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726251520 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24103 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a8726257664 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726257664 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34102 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a8726282240 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8726249600 a8726282240 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8726249472 a8726380544 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726380544 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a8726773760 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726773760 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8726249472 a8726249472 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249472 a8734638080 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8734638080 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8726249472 a8759803904 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8759803904 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8726249472 a8726249472 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249472 a9263120384 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9263120384 a11427512834 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a8726249472 a10873733120 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10873733120 a11427512834 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a8726249472 a8726249472 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249472 a43085987840 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43085987840) (by decide +kernel) (transport p5_43201 p4_1023 a2097674 a43085987840 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8726249472 a146165202944 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146165202944 a713101412360 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8726249472 a558482063360 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558482063360 a713101412360 (by decide +kernel) r88))

def a137573302272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false)}

def a137573302274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573304320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573310464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573335040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a171933040640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false),((4,2),false)}

theorem r217 : RobS (insert first (PHP 5 4)) 2 (↑a137573302272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573302272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573302272 a137573302274 (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) r75))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573302272 a137573302274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a137573302272 a137573302280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302280 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573302304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302304 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137573302272 a137573302400 ((0,3),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a137573302272 a137573302784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302784 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a137573302272 a137573304320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573304320 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24103 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573310464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573310464 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137573302272 a137573335040 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573302400 a137573335040 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a137573826560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573826560 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137573302272 a137575399424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575399424 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137581690880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581690880 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137573302272 a137606856704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606856704 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a138110173184 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110173184 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137573302272 a139720785920 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720785920 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a146163236864 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163236864 a713099446280 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a137573302272 a171933040640 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933040640) (by decide +kernel) (transport p5_43201 p4_1203 a2097674 a171933040640 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a687329116160 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687329116160 a713099446280 (by decide +kernel) r91))

def a687194767488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,2),false),((4,3),false)}

def a687194767490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,2),false),((4,3),false)}

def a687194767496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,2),false),((4,3),false)}

def a687194768000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,2),false),((4,3),false)}

def a687194769536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,2),false),((4,3),false)}

def a687194775680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,2),false),((4,3),false)}

def a687194800256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,2),false),((4,3),false)}

def a687194898560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,2),false),((4,3),false)}

def a687195291776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,2),false),((4,3),false)}

def a687228321920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,2),false),((4,3),false)}

def a687328985216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,2),false),((4,3),false)}

def a725883159170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r218 : RobS (insert first (PHP 5 4)) 2 (↑a687194767488 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687194767488 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687194767488 a687194767490 (by decide +kernel) (cube_mono a687194767490 a687733743770 (by decide +kernel) r104))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687194767488 a687194767490 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767490 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687194767488 a687194767496 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767496 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687194767488 a687194767520 ((0,2),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a687194767488 a687194767488 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767488 a687194768000 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194768000 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687194767488 a687194769536 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769536 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687194767488 a687194775680 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194775680 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687194767488 a687194800256 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194800256 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767488 a687194898560 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898560 a725883159170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159170) (by decide +kernel) (transport p5_40123 p4_3120 a551911719530 a725883159170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767488 a687195291776 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291776 a713099315336 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a687194767488 a687196864640 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864640 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687194767488 a687203156096 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156096 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687194767488 a687228321920 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321920 a725883159170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159170) (by decide +kernel) (transport p5_40123 p4_3120 a551911719530 a725883159170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767488 a687328985216 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985216 a713099315336 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a687194767488 a687731638400 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638400 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687194767488 a689342251136 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251136 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687194767488 a713099315336 ((4,0),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a687194767488 a725883159170 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159170) (by decide +kernel) (transport p5_40123 p4_3120 a551911719530 a725883159170 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687194767488 a687194767488 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767488 a687194767488 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558345748608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,3),false)}

def a558345748616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345748640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345749120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,0),false),((4,3),false)}

def a558346272896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false),((4,3),false)}

def a558479966336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false),((4,3),false)}

def a661963940000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r219 : RobS (insert first (PHP 5 4)) 2 (↑a558345748608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345748608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748608 a558345748610 (by decide +kernel) r13)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748608 a558345748610 ((0,0),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a558345748608 a558345748616 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748616 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345748608 a558345748640 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748640 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748608 a558345749120 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345749120 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558345748608 a558345750656 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750656 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558345748608 a558345756800 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756800 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558345748608 a558345781376 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781376 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558345879680 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879680 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345748608 a558346272896 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272896 a713099315336 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a558345748608 a558347845760 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845760 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558354137216 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137216 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558345748608 a558379303040 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303040 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345748608 a558479966336 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966336 a713099315336 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a558345748608 a558882619520 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619520 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a560493232256 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232256 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748608 a661963940000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748608 a713099315336 ((4,2),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2281701504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false)}

def a2281701506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((3,3),false)}

def a2281701536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((3,3),false)}

def a2281702016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false),((3,3),false)}

def a2281703552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false),((3,3),false)}

def a2281709696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false),((3,3),false)}

def a2281734272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false),((3,3),false)}

def a2281832576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,3),false)}

def a2283798656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((3,3),false)}

def a10871636096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a36641439872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139720654976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a140024750240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r220 : RobS (insert first (PHP 5 4)) 2 (↑a2281701504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2281701504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701504 a2281701506 (by decide +kernel) (cube_mono a2281701506 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701504 a2281701506 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701506 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2281701512 ((0,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a2281701504 a2281701536 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701536 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a2281702016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281702016 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a2281701504 a2281703552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703552 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a2281701504 a2281709696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709696 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a2281701504 a2281734272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734272 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2281832576 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832576 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a2281701504 a2282225792 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225792 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2283798656 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798656 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2290090112 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090112 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a2281701504 a140024750240 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a11425415810 ((3,2),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a10871636096 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636096 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a2281701504 a36641439872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641439872) (by decide +kernel) (transport p5_34012 p4_1302 a524810 a36641439872 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2281701504 a139720654976 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654976 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a552037515392 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515392 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))

def a2684354688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false)}

def a2684354690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((3,3),false)}

def a2684354696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((3,3),false)}

def a2684355200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,2),false),((3,3),false)}

def a2684356736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,2),false),((3,3),false)}

def a2684362880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,2),false),((3,3),false)}

def a2684387456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,2),false),((3,3),false)}

def a2684485760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((3,3),false)}

def a2684878976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((3,3),false)}

def a11274289280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,0),false)}

def a37044093056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37145282696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

theorem r221 : RobS (insert first (PHP 5 4)) 2 (↑a2684354688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2684354688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2684354688 a2684354690 (by decide +kernel) (cube_mono a2684354690 a140125413530 (by decide +kernel) r108))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2684354688 a2684354690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354690 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2684354688 a2684354696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354696 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2684354688 a2684354720 ((0,2),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a2684354688 a2684354688 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354688 a2684355200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684355200 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a2684354688 a2684356736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356736 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a2684354688 a2684362880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362880 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a2684354688 a2684387456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387456 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2684354688 a2684485760 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485760 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a2684354688 a2684878976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878976 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2684354688 a2686451840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451840 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2684354688 a37052481664 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481664 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a2684354688 a37145282696 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2684354688 a11425415810 ((3,1),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a2684354688 a2684354688 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354688 a2684354688 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354688 a11274289280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289280 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a2684354688 a37044093056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37044093056) (by decide +kernel) (transport p5_30412 p4_3210 a2097674 a37044093056 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2684354688 a140123308160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308160 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2684354688 a552440168576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168576 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))

def a2181038208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false)}

def a2181038216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((3,3),false)}

def a2181038240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((3,3),false)}

def a2181038720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false),((3,3),false)}

def a2181040256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false),((3,3),false)}

def a2181046400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false),((3,3),false)}

def a2181070976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false),((3,3),false)}

def a2181562496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,3),false)}

def a2183135360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,3),false)}

def a36540776576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a139619991680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,2),false)}

theorem r222 : RobS (insert first (PHP 5 4)) 2 (↑a2181038208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2181038208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038208 a2181038210 (by decide +kernel) r17)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038208 a2181038210 ((0,0),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a2181038208 a2181038216 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038216 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181038208 a2181038240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038240 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a2181038720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038720 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a2181038208 a2181040256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040256 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a2181038208 a2181046400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046400 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a2181038208 a2181070976 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070976 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a2181169280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169280 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181038208 a2181562496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562496 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a2183135360 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135360 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a2189426816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426816 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a140024750240 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181038208 a37145282696 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a10770972800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972800 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2181038208 a36540776576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36540776576) (by decide +kernel) (transport p5_30412 p4_3012 a2097674 a36540776576 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2181038208 a139619991680 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991680 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a551936852096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852096 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))

def a9126805632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false)}

def a9126805634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,0),false)}

def a9126805640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((4,0),false)}

def a9126805664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((4,0),false)}

def a9126806144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,2),false),((4,0),false)}

def a9126807680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,2),false),((4,0),false)}

def a9126813824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,2),false),((4,0),false)}

def a9126838400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126936704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,0),false)}

def a9128902784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,2),false),((4,0),false)}

def a9261023360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a43486544000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false),((4,1),false)}

theorem r223 : RobS (insert first (PHP 5 4)) 2 (↑a9126805632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9126805632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9126805632 a9126805634 (by decide +kernel) (cube_mono a9126805634 a146567864474 (by decide +kernel) r105))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9126805632 a9126805634 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805634 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805632 a9126805640 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805640 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805632 a9126805664 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805664 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9126805632 a9126805632 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805632 a9126806144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126806144 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9126805632 a9126807680 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9126838280 a9126807680 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a9126805632 a9126813824 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813824 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805632 a9126838400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126838400 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805632 a9126936704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936704 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9126805632 a9127329920 ((2,1),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a9126805632 a9128902784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902784 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805632 a9135194240 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194240 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805632 a9160360064 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160360064 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a9126805632 a9261023360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023360 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a9126805632 a9126805632 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805632 a11274289280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289280 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a9126805632 a9126805632 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805632 a43486544000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43486544000) (by decide +kernel) (transport p5_43012 p4_0123 a8396810 a43486544000 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a9126805632 a146565759104 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759104 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a9126805632 a558882619520 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619520 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r223

end RUPResearch.KernelDominance7
