import KernelDominance7Node18

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a35651712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false)}

def a35651744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,0),false)}

def a35652224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((3,0),false)}

def a35653760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((3,0),false)}

def a35659904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((3,0),false)}

def a35684480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((3,0),false)}

def a8625586304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,0),false)}

def a34395390080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,1),false)}

theorem r304 : RobS (insert first (PHP 5 4)) 2 (↑a35651712 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35651712 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35651712 a35651714 (by decide +kernel) (cube_mono a35651714 a138011484314 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35651712 a35651714 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651714 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651712 a35651720 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651720 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651712 a35651744 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651744 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35651712 a35651712 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651712 a35652224 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35652224 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35651712 a35653760 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35684360 a35653760 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a35651712 a35659904 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659904 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651712 a35684480 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35684480 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651712 a35782784 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782784 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35651712 a36176000 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36176000 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a35651712 a35651712 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651712 a44040320 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040320 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a35651712 a35651712 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651712 a169869440 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869440 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651712 a572522624 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522624 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651712 a2183135360 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135360 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651712 a8625586304 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586304 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35651712 a34395390080 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34395390080) (by decide +kernel) (transport p5_34201 p4_0123 a2149582850 a34395390080 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a35651712 a137474605184 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605184 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a35651712 a549791465600 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465600 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a537002112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false)}

def a537002114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,2),false)}

def a537002624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,2),false)}

def a537004160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,2),false)}

def a537010304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,2),false)}

def a537034880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,2),false)}

def a34896740480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a137975955584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,2),false)}

theorem r305 : RobS (insert first (PHP 5 4)) 2 (↑a537002112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a537002112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537002112 a537002114 (by decide +kernel) (cube_mono a537002114 a137978060954 (by decide +kernel) r128))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537002112 a537002114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002114 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537002112 a537002120 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002120 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537002112 a537002144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002144 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a537002112 a537002112 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537002112 a537002624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002624 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a537002112 a537004160 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537034760 a537004160 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a537002112 a537010304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537010304 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537002112 a537034880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a537034880 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537002112 a537002112 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537002112 a537526400 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526400 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a537002112 a539099264 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099264 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537002112 a545390720 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390720 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a537002112 a570556544 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556544 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a537002112 a671219840 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219840 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a537002112 a537002112 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537002112 a2684485760 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485760 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a537002112 a9126936704 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936704 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a537002112 a34896740480 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896740480) (by decide +kernel) (transport p5_24301 p4_0123 a2149582850 a34896740480 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a537002112 a137975955584 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955584 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a537002112 a550292816000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292816000 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a142606338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false)}

def a142606466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,1),false)}

def a142606850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((3,1),false)}

def a142608386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false)}

def a142639106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,1),false)}

def a142737410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,1),false)}

def a144703490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,1),false)}

def a679477250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,2),false)}

def a34502344706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r306 : RobS (insert first (PHP 5 4)) 2 (↑a142606338 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a142606338 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142606338 a142606346 (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) r94))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142606338 a142606338 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a142606346 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a142606338 a142606370 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606370 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a142606338 a142606466 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606466 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142606850 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606850 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a142606338 a142608386 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608386 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142614530 ((1,2),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a142606338 a142639106 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639106 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a142606338 a142737410 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737410 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a142606338 a143130626 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a144703490 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703490 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142606338 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a176160770 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160770 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142606338 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a679477250 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477250 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a142606338 a2290089986 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089986 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a142606338 a8732540930 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540930 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a142606338 a34502344706 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502344706) (by decide +kernel) (transport p5_34021 p4_1032 a537395714 a34502344706 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a142606338 a137581559810 ((4,2),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a142606338 a549898420226 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420226 a552045936746 (by decide +kernel) r94))

def a41943072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false)}

def a41943200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,0),false)}

def a41943584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((3,0),false)}

def a41945120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((3,0),false)}

def a41951264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((3,0),false)}

def a41975840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((3,0),false)}

def a8631877664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a34401681440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,1),false)}

theorem r307 : RobS (insert first (PHP 5 4)) 2 (↑a41943072 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a41943072 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41943072 a41943074 (by decide +kernel) (cube_mono a41943074 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41943072 a41943074 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943074 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a41943072 a41943080 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943080 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a41943072 a41943072 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943072 a41943200 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943200 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a41943072 a41943584 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943584 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a41943072 a41945120 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a41951240 a41945120 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a41943072 a41951264 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41951264 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a41943072 a41975840 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975840 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a41943072 a42074144 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074144 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a41943072 a42467360 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467360 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a41943072 a44040224 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040224 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a41943072 a41943072 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943072 a41943072 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943072 a176160800 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160800 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943072 a578813984 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813984 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943072 a2189426720 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426720 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a41943072 a8631877664 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877664 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a41943072 a34401681440 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34401681440) (by decide +kernel) (transport p5_34021 p4_0123 a2149582850 a34401681440 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a41943072 a137480896544 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896544 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a41943072 a549797756960 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756960 a551945273450 (by decide +kernel) r95))

def a545259522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false)}

def a545259650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,2),false)}

def a545260034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((3,2),false)}

def a545267714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,2),false)}

def a545292290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,2),false)}

def a545390594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,2),false)}

def a34904997890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,1),false)}

def a137984212994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,2),false)}

theorem r308 : RobS (insert first (PHP 5 4)) 2 (↑a545259522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a545259522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545259522 a545259530 (by decide +kernel) (cube_mono a545259530 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545259522 a545259522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259522 a545259530 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259530 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a545259522 a545259554 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259554 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a545259522 a545259650 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259650 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a545259522 a545260034 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545260034 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a545259522 a545261570 ((1,1),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a545259522 a545267714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267714 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a545259522 a545292290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292290 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a545259522 a545390594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390594 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a545259522 a545783810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783810 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a545259522 a547356674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356674 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a545259522 a545259522 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259522 a578813954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813954 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a545259522 a679477250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477250 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a545259522 a545259522 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259522 a37052481538 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481538 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a545259522 a9135194114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194114 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a545259522 a34904997890 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34904997890) (by decide +kernel) (transport p5_04321 p4_0123 a2149582850 a34904997890 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a545259522 a137984212994 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212994 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a545259522 a550301073410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073410 a586808328298 (by decide +kernel) r96))

def a2147614752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false)}

def a2147614754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,3),false)}

def a2147615264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((3,3),false)}

def a2147616800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((3,3),false)}

def a2147622944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147647520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,3),false)}

def a36507353120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a551903428640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,3),false)}

theorem r309 : RobS (insert first (PHP 5 4)) 2 (↑a2147614752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147614752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614752 a2147614754 (by decide +kernel) (cube_mono a2147614754 a551911850090 (by decide +kernel) r127))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614752 a2147614754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614754 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2147614752 a2147614760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614760 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2147614752 a2147614752 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614752 a2147614880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614880 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147614752 a2147615264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615264 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147614752 a2147616800 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147622920 a2147616800 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a2147614752 a2147622944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147622944 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2147614752 a2147647520 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647520 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2147614752 a2147614752 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614752 a2148139040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139040 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2147614752 a2149711904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711904 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614752 a2156003360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003360 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2147614752 a2181169184 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169184 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147614752 a2281832480 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832480 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2147614752 a2684485664 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485664 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2147614752 a2147614752 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614752 a10737549344 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549344 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147614752 a36507353120 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507353120) (by decide +kernel) (transport p5_24031 p4_0123 a2149582850 a36507353120 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a2147614752 a139586568224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568224 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2147614752 a551903428640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428640 a551911850090 (by decide +kernel) r127))

def a8519682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false)}

def a8519690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,3),false)}

def a8519714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,3),false)}

def a8520194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false)}

def a8527874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,3),false)}

def a34368258050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,1),false)}

def a137447473154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,2),false)}

theorem r310 : RobS (insert first (PHP 5 4)) 2 (↑a8519682 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8519682 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519682 a8519690 (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r127))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519682 a8519682 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a8519690 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a8519682 a8519714 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519714 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a8519682 a8519810 ((0,3),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a8519682 a8520194 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8520194 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8519682 a8521730 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521730 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519682 a8527874 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527874 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a8519682 a8552450 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552450 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a8519682 a8519682 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a137985925154 ((2,1),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a8519682 a34504837130 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8519682 a8519682 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a42074114 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a8519682 a142737410 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737410 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8519682 a545390594 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390594 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8519682 a2156003330 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003330 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8519682 a8598454274 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454274 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8519682 a34368258050 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368258050) (by decide +kernel) (transport p5_20413 p4_0312 a2097674 a34368258050 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8519682 a137447473154 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473154 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a8519682 a549764333570 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333570 a551911850090 (by decide +kernel) r127))

def a2228226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false)}

def a2228234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,2),false)}

def a2228354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,2),false)}

def a2228738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false)}

def a2230274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false)}

def a2236418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,2),false)}

def a2260994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,2),false)}

def a136445954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,1),false)}

def a2149711874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,3),false)}

def a34361966594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((4,1),false)}

def a549758042114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((4,3),false)}

theorem r311 : RobS (insert first (PHP 5 4)) 2 (↑a2228226 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2228226 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2228226 a2228234 (by decide +kernel) (cube_mono a2228234 a137978060954 (by decide +kernel) r128))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2228226 a2228226 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228226 a2228234 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228234 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a2228226 a2228258 ((0,2),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a2228226 a2228354 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228354 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a2228226 a2228738 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228738 a11427512834 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a2228226 a2230274 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228226 a2236418 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2236418 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a2228226 a2260994 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2260994 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228226 a2228226 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228226 a551910277250 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2228226 a2228226 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228226 a34504837130 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2228226 a35782658 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782658 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a2228226 a136445954 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445954 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228226 a539099138 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099138 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a2228226 a2149711874 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711874 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228226 a8592162818 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162818 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a2228226 a34361966594 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361966594) (by decide +kernel) (transport p5_20413 p4_0213 a2097674 a34361966594 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2228226 a137441181698 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181698 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a2228226 a549758042114 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042114 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a136314882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false)}

def a136314914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,1),false)}

def a136315394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((3,1),false)}

def a136316930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false)}

def a136323074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((3,1),false)}

def a2283798530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,3),false)}

def a34496053250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,1),false)}

theorem r312 : RobS (insert first (PHP 5 4)) 2 (↑a136314882 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a136314882 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136314882 a136314890 (by decide +kernel) (cube_mono a136314890 a138112147610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136314882 a136314882 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314882 a136314890 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314890 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136314882 a136314914 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314914 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a136315010 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315010 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136314882 a136315394 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315394 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a136314882 a136316930 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a136323074 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136323074 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136314882 a136347650 ((1,3),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a136314882 a136445954 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445954 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a136839170 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a136314882 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314882 a144703490 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703490 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a169869314 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869314 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a136314882 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314882 a673185794 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185794 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136314882 a2283798530 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798530 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a8726249474 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249474 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a136314882 a34496053250 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496053250) (by decide +kernel) (transport p5_34021 p4_1023 a537395714 a34496053250 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a136314882 a137575268354 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268354 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a136314882 a549892128770 ((4,3),false) (by decide +kernel) (by decide +kernel) r44)

def a2149580802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false)}

def a2149580834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,3),false)}

def a2149581314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((3,3),false)}

def a2149588994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((3,3),false)}

def a2149613570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,3),false)}

def a36509319170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,1),false)}

def a551905394690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,3),false)}

theorem r313 : RobS (insert first (PHP 5 4)) 2 (↑a2149580802 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2149580802 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149580802 a2149580810 (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149580802 a2149580802 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580802 a2149580810 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2149580802 a2149580834 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580834 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2149580802 a2149580930 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580930 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2149580802 a2149581314 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149581314 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2149580802 a2149582850 ((1,1),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a2149580802 a2149588994 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149588994 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2149580802 a2149613570 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613570 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2149580802 a2149711874 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711874 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580802 a2150105090 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580802 a2149580802 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580802 a2157969410 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969410 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2149580802 a2183135234 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135234 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580802 a2283798530 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798530 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580802 a2686451714 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451714 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2149580802 a2149580802 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580802 a10739515394 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515394 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2149580802 a36509319170 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36509319170) (by decide +kernel) (transport p5_04231 p4_0123 a2149582850 a36509319170 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a2149580802 a139588534274 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534274 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2149580802 a551905394690 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394690 a551913816170 (by decide +kernel) r121))

def a8388744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false)}

def a8389256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,3),false)}

def a8390792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,3),false)}

def a8396936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false)}

def a8421512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false)}

def a8598323336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,0),false)}

def a34368127112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,1),false)}

def a137447342216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,2),false)}

theorem r314 : RobS (insert first (PHP 5 4)) 2 (↑a8388744 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8388744 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388744 a137986318490 (by decide +kernel) r122)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388744 a137986318490 ((0,0),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a8388744 a8388744 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a8632009385 ((0,2),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a8388744 a8388744 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a8389256 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389256 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a8388744 a8390792 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390792 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a8388744 a8396936 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396936 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a8388744 a8421512 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421512 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a8519816 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519816 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8388744 a8913032 ((2,1),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a8388744 a10485896 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485896 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8388744 a8388744 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a41943176 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943176 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8388744 a142606472 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606472 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a545259656 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259656 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8388744 a2155872392 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872392 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a8388744 a8598323336 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323336 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8388744 a34368127112 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368127112) (by decide +kernel) (transport p5_04213 p4_1302 a524810 a34368127112 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a8388744 a137447342216 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342216 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8388744 a549764202632 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202632 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))

def a2097192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false)}

def a2097704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,2),false)}

def a2099240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,2),false)}

def a2105384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false)}

def a2129960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,2),false)}

def a8592031784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,0),false)}

def a34361835560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,1),false)}

def a549757911080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,3),false)}

theorem r315 : RobS (insert first (PHP 5 4)) 2 (↑a2097192 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2097192 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097192 a551913816170 (by decide +kernel) r121)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097192 a551913816170 ((0,0),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a2097192 a2097192 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097192 a2097192 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097192 a8625717929 ((0,3),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a2097192 a2097704 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097704 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2097192 a2099240 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099240 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2097192 a2105384 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105384 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097192 a2129960 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129960 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2097192 a2228264 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228264 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2097192 a2621480 ((2,1),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a2097192 a2097192 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097192 a10485800 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485800 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2097192 a35651624 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651624 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2097192 a136314920 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314920 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097192 a538968104 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968104 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2097192 a2149580840 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580840 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2097192 a8592031784 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031784 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2097192 a34361835560 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361835560) (by decide +kernel) (transport p5_04213 p4_1203 a524810 a34361835560 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2097192 a137441050664 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050664 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a2097192 a549757911080 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911080 a551913816170 (by decide +kernel) r121))

def a131082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false)}

def a133130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false)}

def a139274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false)}

def a163850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false)}

def a34359869450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,1),false)}

def a137439084554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,2),false)}

def a549755944970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,3),false)}

theorem r316 : RobS (insert first (PHP 5 4)) 2 (↑a131082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131082 a551911850090 (by decide +kernel) r127)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131082 a131082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a131082 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a551911850090 ((0,2),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a131082 a137978060954 ((0,3),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a131082 a131594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a131082 a133130 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a139274 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a131082 a163850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a131082 a131082 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a655370 ((2,1),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a131082 a2228234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228234 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a131082 a8519690 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a131082 a33685514 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a131082 a134348810 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a537001994 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001994 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a131082 a2147614730 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a131082 a8590065674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a131082 a34359869450 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359869450) (by decide +kernel) (transport p5_02413 p4_0123 a524810 a34359869450 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a131082 a137439084554 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a131082 a549755944970 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r127))

def a8388768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false)}

def a8389280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((2,3),false)}

def a8390816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((2,3),false)}

def a8396960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,3),false)}

def a8421536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,3),false)}

def a8598323360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((4,0),false)}

def a34368127136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((4,1),false)}

theorem r317 : RobS (insert first (PHP 5 4)) 2 (↑a8388768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8388768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388768 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388768 a34502871206 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8388768 a8632009385 ((0,1),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a8388768 a8388768 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388768 a8388768 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388768 a8389280 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389280 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a8388768 a8390816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390816 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a8388768 a8396960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396960 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a8388768 a8421536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421536 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388768 a8519840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519840 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8388768 a8913056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913056 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388768 a10485920 ((2,2),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a8388768 a8388768 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388768 a41943200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943200 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8388768 a142606496 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606496 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388768 a545259680 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259680 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388768 a2155872416 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872416 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a8388768 a8598323360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323360 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8388768 a34368127136 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368127136) (by decide +kernel) (transport p5_02413 p4_3210 a2097674 a34368127136 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8388768 a137447342240 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342240 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388768 a549764202656 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202656 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))

def a8388738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false)}

def a8389250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,3),false)}

def a8390786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false)}

def a8396930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,3),false)}

def a8421506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false)}

def a34368127106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,1),false)}

def a137447342210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,2),false)}

theorem r318 : RobS (insert first (PHP 5 4)) 2 (↑a8388738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8388738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388738 a137986318490 (by decide +kernel) r122)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388738 a8388738 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a137986318490 ((0,1),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a8388738 a34502871206 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8388738 a8388738 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a8389250 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389250 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8388738 a8390786 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390786 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8388738 a8396930 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396930 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8388738 a8421506 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421506 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a8519810 ((2,0),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a8388738 a8913026 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a10485890 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485890 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8388738 a8388738 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a41943170 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943170 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a142606466 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606466 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02134 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a545259650 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259650 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8388738 a2155872386 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872386 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8388738 a8598323330 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323330 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a34368127106 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368127106) (by decide +kernel) (transport p5_02413 p4_3012 a2097674 a34368127106 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8388738 a137447342210 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342210 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8388738 a549764202626 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202626 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))

def a2097312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false)}

def a2097824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((2,2),false)}

def a2099360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((2,2),false)}

def a2105504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false)}

def a2130080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,2),false)}

def a8592031904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((4,0),false)}

def a34361835680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((4,1),false)}

theorem r319 : RobS (insert first (PHP 5 4)) 2 (↑a2097312 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2097312 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097312 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097312 a34496579750 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2097312 a8625717929 ((0,1),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a2097312 a2097312 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097312 a2097312 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097312 a2097824 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097824 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a2097312 a2099360 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099360 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a2097312 a2105504 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105504 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097312 a2130080 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130080 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a2097312 a2228384 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228384 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2097312 a2621600 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621600 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097312 a2097312 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097312 a10485920 ((2,3),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a2097312 a35651744 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651744 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2097312 a136315040 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315040 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097312 a538968224 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968224 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a2097312 a2149580960 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580960 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097312 a8592031904 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031904 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2097312 a34361835680 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361835680) (by decide +kernel) (transport p5_02413 p4_2310 a2097674 a34361835680 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2097312 a137441050784 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050784 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a2097312 a549757911200 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911200 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r319

end RUPResearch.KernelDominance7
