import KernelDominance8Node6

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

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

theorem r112 : RobS (insert first (PHP 5 4)) 2 (↑a655368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a655368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655368 a655370 (by decide +kernel) r9)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655368 a655370 ((0,0),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a655368 a655368 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a655400 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655400 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a655368 a655496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655496 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a655368 a655880 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655880 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a657416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a657416 a713099446280 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024881184 a713099446280 (by decide +kernel) (by decide +kernel) r40)))
  · exact Or.inl (branch_weaken a655368 a663560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663560 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a688136 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688136 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a655368 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a655368 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a551910277256 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655368 a137985925160 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655368 a34209800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209800 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a655368 a134873096 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873096 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a537526280 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537526280) (by decide +kernel) (transport p5_20314 p4_1023 a2097674 a537526280 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a655368 a2148139016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139016 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a8590589960 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589960 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a655368 a34360393736 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360393736) (by decide +kernel) (transport p5_20413 p4_1023 a131594 a34360393736 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a655368 a137439608840 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608840 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a549756469256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469256 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a41943048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false)}

def a41943080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,0),false)}

def a41943176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,0),false)}

def a41943560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((3,0),false)}

def a41945096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,0),false)}

def a41975816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,0),false)}

def a44040200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,0),false)}

def a537395714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false)}

def a578813960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,2),false)}

def a8631877640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,0),false)}

def a34401681416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,1),false)}

theorem r113 : RobS (insert first (PHP 5 4)) 2 (↑a41943048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a41943048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41943048 a41943050 (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r44))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41943048 a41943050 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a41943048 a41943048 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a41943080 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943080 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a41943048 a41943176 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943176 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a41943048 a41943560 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943560 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a41943048 a41945096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a41945096 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943048 a41951240 ((1,2),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a41943048 a41975816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975816 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a41943048 a42074120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074120 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a41943048 a42467336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467336 a8634565130 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a41943048 a44040200 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040200 a8634565130 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a41943048 a41943048 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a41943048 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a176160776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160776 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943048 a578813960 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a578813960) (by decide +kernel) (transport p5_30214 p4_0213 a8396810 a578813960 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a41943048 a2189426696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426696 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a41943048 a8631877640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877640 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a41943048 a34401681416 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34401681416) (by decide +kernel) (transport p5_04321 p4_1032 a537395714 a34401681416 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a41943048 a137480896520 ((4,2),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a41943048 a549797756936 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756936 a551945273450 (by decide +kernel) r44))

def a2149580808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false)}

def a2149580810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,3),false)}

def a2149580840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,3),false)}

def a2149581320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,3),false)}

def a2149582856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149589000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false)}

def a2149613576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,3),false)}

def a2149711880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false)}

def a2157969416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,3),false)}

def a2183135240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false)}

def a2686451720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a36509319176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a551905394696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,3),false)}

def a551913816170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r114 : RobS (insert first (PHP 5 4)) 2 (↑a2149580808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2149580808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149580808 a2149580810 (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149580808 a2149580810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a2149580840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580840 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2149580808 a2149580936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580936 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149581320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2149582850 a2149581320 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a2149580808 a2149582856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149582856 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149589000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149613576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613576 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2149580808 a2149711880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711880 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2150105096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105096 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a2157969416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969416 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2149580808 a2183135240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135240 a140024750120 (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a2149580808 a2283798536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798536 a140024750120 (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a2149580808 a2686451720 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2686451720) (by decide +kernel) (transport p5_32014 p4_2310 a2097674 a2686451720 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a10739515400 ((4,0),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a2149580808 a36509319176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36509319176) (by decide +kernel) (transport p5_04231 p4_1230 a537395714 a36509319176 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2149580808 a139588534280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534280 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a551905394696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394696 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))

def a2147614728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false)}

def a2147614730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,3),false)}

def a2147614760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,3),false)}

def a2147615240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,3),false)}

def a2147616776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,3),false)}

def a2147647496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,3),false)}

def a2684485640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false)}

def a36507353096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,1),false)}

def a551903428616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,3),false)}

theorem r115 : RobS (insert first (PHP 5 4)) 2 (↑a2147614728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147614728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614728 a2147614730 (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r54))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614728 a2147614730 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a2147614760 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614760 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a2147614728 a2147614856 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614856 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2147614728 a2147615240 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615240 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2147614728 a2147616776 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147616776 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2147622920 ((1,2),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a2147614728 a2147647496 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647496 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a2148139016 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139016 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2149711880 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711880 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2156003336 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003336 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a2147614728 a2181169160 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169160 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2147614728 a2281832456 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832456 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2684485640 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2684485640) (by decide +kernel) (transport p5_32014 p4_2301 a8396810 a2684485640 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a10737549320 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549320 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2147614728 a36507353096 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507353096) (by decide +kernel) (transport p5_04231 p4_1032 a537395714 a36507353096 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147614728 a139586568200 ((4,2),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a2147614728 a551903428616 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428616 a551911850090 (by decide +kernel) r54))

def a35651592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false)}

def a35651624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,0),false)}

def a35651720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,0),false)}

def a35652104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,0),false)}

def a35653640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,0),false)}

def a35659784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false)}

def a35782664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,0),false)}

def a572522504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,2),false)}

def a8625586184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,0),false)}

def a8625717929 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a34395389960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,1),false)}

theorem r116 : RobS (insert first (PHP 5 4)) 2 (↑a35651592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35651592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35651592 a35651594 (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35651592 a35651594 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a35651624 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651624 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a35651592 a35651720 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651720 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a35652104 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35652104 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a35651592 a35653640 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653640 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a35659784 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a35684360 ((1,3),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a35651592 a35782664 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782664 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a35651592 a36175880 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175880 a8634565130 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a44040200 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040200 a8634565130 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a169869320 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869320 a140024750120 (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a35651592 a572522504 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a572522504) (by decide +kernel) (transport p5_32014 p4_2013 a2097674 a572522504 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a35651592 a2183135240 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135240 a140024750120 (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a35651592 a8625586184 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586184 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a35651592 a34395389960 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34395389960) (by decide +kernel) (transport p5_04321 p4_1023 a537395714 a34395389960 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a35651592 a137474605064 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605064 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a549791465480 ((4,3),false) (by decide +kernel) (by decide +kernel) r13)

def a34078848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false)}

def a34078856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,0),false)}

def a34078880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,0),false)}

def a34079360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,0),false)}

def a34080896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,0),false)}

def a34087040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,0),false)}

def a34111616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,0),false)}

def a36176000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,0),false)}

def a42467456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,0),false)}

def a570949760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,2),false)}

def a8624013440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,0),false)}

def a34393817216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,1),false)}

theorem r117 : RobS (insert first (PHP 5 4)) 2 (↑a34078848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34078848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34078848 a34078850 (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34078848 a34078850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34078856 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078856 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34078848 a34078880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078880 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a34079360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34079360 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34078848 a34080896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34080896 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34087040 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8592064520 a34087040 (by decide +kernel) (by decide +kernel) r31))
  · exact Or.inl (branch_weaken a34078848 a34111616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111616 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34209920 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209920 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a36176000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36176000 a8634565250 (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a34078848 a42467456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467456 a8634565250 (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a168296576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296576 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a570949760 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a570949760) (by decide +kernel) (transport p5_32014 p4_0213 a8396810 a570949760 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a34078848 a2181562496 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562496 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a8624013440 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013440 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a34078848 a34393817216 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393817216) (by decide +kernel) (transport p5_24301 p4_1032 a537395714 a34393817216 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a34078848 a137473032320 ((4,2),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a34078848 a549789892736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892736 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a524424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false)}

def a524936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,1),false)}

def a526472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false)}

def a532616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,1),false)}

def a557192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,1),false)}

def a537395336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,2),false)}

def a8590459016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,0),false)}

def a34360262792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,1),false)}

def a137439477896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,2),false)}

theorem r118 : RobS (insert first (PHP 5 4)) 2 (↑a524424 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524424 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524424 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524424 a137978454170 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a524424 a524424 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a8624145065 ((0,2),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a524424 a524424 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a524936 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524936 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a526472 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526472 a713099315336 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750240 a713099315336 (by decide +kernel) (by decide +kernel) r45)))
  · exact Or.inl (branch_weaken a524424 a532616 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532616 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a557192 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557192 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a655496 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655496 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a524424 a524424 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a2621576 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621576 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a8913032 ((2,3),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a524424 a34078856 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078856 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a524424 a134742152 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742152 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a537395336 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537395336) (by decide +kernel) (transport p5_02314 p4_1320 a2097674 a537395336 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a524424 a2148008072 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008072 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a8590459016 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459016 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a524424 a34360262792 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360262792) (by decide +kernel) (transport p5_02413 p4_1302 a131594 a34360262792 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a524424 a137439477896 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477896 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a549756338312 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338312 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a524328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false)}

def a524840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,1),false)}

def a526376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false)}

def a532520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,1),false)}

def a557096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false)}

def a34078760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,0),false)}

def a537395240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,2),false)}

def a2148007976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,3),false)}

def a8590458920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,0),false)}

def a34360262696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,1),false)}

def a137439477800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,2),false)}

def a549756338216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,3),false)}

def a713099315240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r119 : RobS (insert first (PHP 5 4)) 2 (↑a524328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524328 a551912243306 (by decide +kernel) r51)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524328 a551912243306 ((0,0),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a524328 a524328 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a524328 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a8624145065 ((0,3),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a524328 a524840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524840 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10243 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a526376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a713099315240 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750120 a713099315240 (by decide +kernel) (by decide +kernel) r46)))
  · exact Or.inl (branch_weaken a524328 a532520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532520 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10243 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a557096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557096 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a524328 a655400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655400 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a524328 a524328 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a2621480 ((2,2),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a524328 a8912936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912936 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a524328 a34078760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078760 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a524328 a134742056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10243 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a537395240 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537395240) (by decide +kernel) (transport p5_02314 p4_1203 a524810 a537395240 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a524328 a2148007976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007976 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a524328 a8590458920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458920 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a524328 a34360262696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360262696) (by decide +kernel) (transport p5_02413 p4_1203 a131594 a34360262696 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a524328 a137439477800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477800 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a549756338216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338216 a551912243306 (by decide +kernel) r51))

def a524298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false)}

def a526346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false)}

def a532490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,1),false)}

def a557066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,1),false)}

def a537395210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,2),false)}

def a2148007946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,3),false)}

def a34360262666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,1),false)}

def a137439477770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,2),false)}

def a549756338186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,3),false)}

theorem r120 : RobS (insert first (PHP 5 4)) 2 (↑a524298 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524298 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524298 a551912243306 (by decide +kernel) r51)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524298 a524298 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a524298 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a551912243306 ((0,2),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a524298 a137978454170 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a524298 a524810 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10243 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a526346 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a713099315210 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750114 a713099315210 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a524298 a532490 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532490 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10243 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a557066 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a524298 a655370 ((2,0),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a524298 a524298 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a2621450 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a8912906 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912906 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a524298 a34078730 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a134742026 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742026 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10243 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a537395210 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537395210) (by decide +kernel) (transport p5_02314 p4_1023 a2097674 a537395210 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a524298 a2148007946 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a524298 a8590458890 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a713099315210 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750114 a713099315210 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a524298 a34360262666 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360262666) (by decide +kernel) (transport p5_02413 p4_1023 a131594 a34360262666 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a524298 a137439477770 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a549756338186 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r51))

def a549757911048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,3),false)}

def a549757911050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,3),false)}

def a549757911080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,3),false)}

def a549757911560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((4,3),false)}

def a549757913096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757919240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757943816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758042120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,3),false)}

def a549766299656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,3),false)}

def a549892128776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a550294781960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a558347845640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,3),false)}

def a584117649416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false),((4,3),false)}

def a661963939880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a687196864520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,2),false),((4,3),false)}

theorem r121 : RobS (insert first (PHP 5 4)) 2 (↑a549757911048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549757911048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757911048 a549757911050 (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757911048 a549757911050 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911048 a549757911080 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911080 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a549757911048 a549757911176 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911176 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911560 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549757913090 a549757911560 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a549757911048 a549757913096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757913096 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757919240 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919240 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757943816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943816 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a549757911048 a549758042120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042120 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549758435336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435336 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911048 a549766299656 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299656 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a549757911048 a549791465480 ((3,0),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a549757911048 a549892128776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128776 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a550294781960 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550294781960) (by decide +kernel) (transport p5_23041 p4_2130 a537395714 a550294781960 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a549757911048 a551905394696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394696 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a549757911048 a558347845640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845640 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a584117649416 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584117649416) (by decide +kernel) (transport p5_40213 p4_1320 a2097674 a584117649416 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549757911048 a687196864520 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864520 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2148007938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false)}

def a2148007970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,3),false)}

def a2148008450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,3),false)}

def a2148009986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,3),false)}

def a2148016130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,3),false)}

def a2148040706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,3),false)}

def a2148139010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,3),false)}

def a2150105090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,3),false)}

def a2684878850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false)}

def a36507746306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,1),false)}

def a551903821826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,3),false)}

theorem r122 : RobS (insert first (PHP 5 4)) 2 (↑a2148007938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2148007938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007938 a2148007946 (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r51))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a2148007946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2148007938 a2148007970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007970 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2148007938 a2148008066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008066 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148008450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008450 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a2148007938 a2148009986 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009986 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148016130 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549757913090 a2148016130 (by decide +kernel) (by decide +kernel) r32))
  · exact Or.inl (branch_weaken a2148007938 a2148040706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040706 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2148007938 a2148139010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139010 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a2150105090 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2156396546 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a2148007938 a2181562370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562370 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2282225666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225666 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2684878850 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2684878850) (by decide +kernel) (transport p5_30214 p4_2301 a8396810 a2684878850 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a10737942530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a2148007938 a36507746306 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507746306) (by decide +kernel) (transport p5_24031 p4_1032 a537395714 a36507746306 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2148007938 a139586961410 ((4,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a2148007938 a551903821826 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821826 a551912243306 (by decide +kernel) r51))

def a8592031752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false)}

def a8592031784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,0),false)}

def a8592031880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,0),false)}

def a8592032264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((4,0),false)}

def a8592033800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((4,0),false)}

def a8592039944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,0),false)}

def a8592162824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,0),false)}

def a8600420360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,0),false)}

def a8726249480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a9128902664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,0),false)}

def a42951770120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,1),false)}

def a43094771720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a146030985224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,2),false)}

theorem r123 : RobS (insert first (PHP 5 4)) 2 (↑a8592031752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8592031752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592031752 a8592031754 (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592031752 a8592031754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a8592031784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031784 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a8592031752 a8592031880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031880 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592032264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592032264 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a8592031752 a8592033800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033800 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592039944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039944 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a8592064520 ((1,3),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a8592031752 a8592162824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162824 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a8592031752 a8592556040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556040 a8634565130 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a8600420360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420360 a8634565130 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8592031752 a8625586184 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586184 a8625717929 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a8592031752 a8726249480 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249480 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a9128902664 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9128902664) (by decide +kernel) (transport p5_23401 p4_2013 a537395714 a9128902664 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8592031752 a10739515400 ((3,3),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a42951770120 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42951770120) (by decide +kernel) (transport p5_40213 p4_1023 a2097674 a42951770120 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8592031752 a146030985224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985224 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a558347845640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845640 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8913024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false)}

def a8913026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((2,3),false)}

def a8915072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((2,3),false)}

def a8921216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((2,3),false)}

def a8945792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false)}

def a545783936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,2),false)}

def a8598847616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,0),false)}

def a34368651392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,1),false)}

def a137447866496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,2),false)}

def a137985925280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

theorem r124 : RobS (insert first (PHP 5 4)) 2 (↑a8913024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8913024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8913024 a8913026 (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8913024 a8913026 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a8913032 ((0,1),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a8913024 a8913056 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913056 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a8913024 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a8913536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913536 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a8913024 a8915072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8915072 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a8913024 a8921216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921216 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a8913024 a8945792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945792 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a137985925280 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925280) (by decide +kernel) (transport p5_20134 p4_3012 a551911719530 a137985925280 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8913024 a8913024 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a8634565250 ((2,2),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a8913024 a8913024 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a42467456 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467456 a8634565250 (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a8913024 a143130752 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130752 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a545783936 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a545783936) (by decide +kernel) (transport p5_20314 p4_3120 a2097674 a545783936 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8913024 a2156396672 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396672 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a8913024 a8598847616 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847616 a8634565250 (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a8913024 a34368651392 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368651392) (by decide +kernel) (transport p5_24013 p4_1302 a524810 a34368651392 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a8913024 a137447866496 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866496 a137985925280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925280) (by decide +kernel) (transport p5_20134 p4_3012 a551911719530 a137985925280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a549764726912 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726912 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r51)))

def a655362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false)}

def a655394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,1),false)}

def a655490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,1),false)}

def a655874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false)}

def a657410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,1),false)}

def a663554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,1),false)}

def a688130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,1),false)}

def a537526274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,2),false)}

def a34360393730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,1),false)}

def a137439608834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,2),false)}

def a137985925154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a549756469250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,3),false)}

theorem r125 : RobS (insert first (PHP 5 4)) 2 (↑a655362 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a655362 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655362 a655370 (by decide +kernel) r9)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655362 a655362 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a655370 ((0,1),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a655362 a655394 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655394 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655490 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655490 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655874 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655874 a11425939970 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425939970) (by decide +kernel) (transport p5_32014 p4_1230 a551911719530 a11425939970 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a657410 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a657410 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a663554 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663554 a137985925154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a688130 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688130 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655362 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a655362 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a551910277250 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655362 a137985925154 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655362 a34209794 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a655362 a134873090 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a537526274 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537526274) (by decide +kernel) (transport p5_20314 p4_0123 a2097674 a537526274 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a655362 a2148139010 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139010 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a8590589954 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a655362 a34360393730 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360393730) (by decide +kernel) (transport p5_20413 p4_0123 a524810 a34360393730 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a655362 a137439608834 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608834 a137985925154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a549756469250 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469250 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8519808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false)}

def a8519816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((2,3),false)}

def a8519840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((2,3),false)}

def a8520320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((2,3),false)}

def a8528000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false)}

def a142737536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,1),false)}

def a545390720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,2),false)}

def a8598454400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,0),false)}

def a34368258176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,1),false)}

def a137447473280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,2),false)}

def a549764333696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,3),false)}

theorem r126 : RobS (insert first (PHP 5 4)) 2 (↑a8519808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8519808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519808 a8519810 (by decide +kernel) r10)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519808 a8519810 ((0,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a8519808 a8519816 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519816 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8519808 a8519840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519840 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8519808 a8519808 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a8520320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8520320 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))
  · exact Or.inl (branch_weaken a8519808 a8521856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521856 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))
  · exact Or.inl (branch_weaken a8519808 a8528000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8528000 a551911844480 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))
  · exact Or.inl (branch_weaken a8519808 a8552576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552576 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519808 a8519808 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a137985925280 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925280) (by decide +kernel) (transport p5_20134 p4_3012 a551911719530 a137985925280 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8519808 a34504837256 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20143 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8519808 a8519808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a42074240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074240 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8519808 a142737536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737536 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20143 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519808 a545390720 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a545390720) (by decide +kernel) (transport p5_20314 p4_3021 a2097674 a545390720 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8519808 a2156003456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003456 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))
  · exact Or.inl (branch_weaken a8519808 a8598454400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454400 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8519808 a34368258176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368258176) (by decide +kernel) (transport p5_20413 p4_3012 a2097674 a34368258176 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8519808 a137447473280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473280 a137985925280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925280) (by decide +kernel) (transport p5_20134 p4_3012 a551911719530 a137985925280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519808 a549764333696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333696 a551911844480 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r54)))

def a8519682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false)}

def a8519690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,3),false)}

def a8519714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,3),false)}

def a8520194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false)}

def a8527874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,3),false)}

def a142737410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,1),false)}

def a545390594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,2),false)}

def a8598454274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,0),false)}

def a34368258050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,1),false)}

def a137447473154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,2),false)}

def a549764333570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,3),false)}

theorem r127 : RobS (insert first (PHP 5 4)) 2 (↑a8519682 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8519682 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519682 a8519690 (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r54))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519682 a8519682 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a8519690 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a8519682 a8519714 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519714 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a8519682 a8519810 ((0,3),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a8519682 a8520194 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8520194 a11433804290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11433804290) (by decide +kernel) (transport p5_32014 p4_3120 a551911719530 a11433804290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519682 a8521730 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521730 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519682 a8527874 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527874 a137985925154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519682 a8552450 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552450 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a8519682 a8519682 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a137985925154 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8519682 a34504837130 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8519682 a8519682 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a42074114 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  · exact Or.inl (branch_weaken a8519682 a142737410 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737410 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519682 a545390594 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a545390594) (by decide +kernel) (transport p5_20314 p4_0321 a2097674 a545390594 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8519682 a2156003330 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003330 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a8519682 a8598454274 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454274 a8632051970 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  · exact Or.inl (branch_weaken a8519682 a34368258050 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368258050) (by decide +kernel) (transport p5_20413 p4_0312 a2097674 a34368258050 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8519682 a137447473154 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473154 a137985925154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519682 a549764333570 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333570 a551911850090 (by decide +kernel) r54))

#print axioms r127

end RUPResearch.KernelDominance8
