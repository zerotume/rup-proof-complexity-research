import KernelDominance7Node10

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a539492352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false)}

def a539492354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,2),false)}

def a539492360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,2),false)}

def a539492384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,2),false)}

def a539492480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,2),false)}

def a539492864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((3,2),false)}

def a539494400 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((3,2),false)}

def a539500544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((3,2),false)}

def a539525120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((3,2),false)}

def a9129426944 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,0),false)}

def a34899230720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,1),false)}

def a137978445824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978485280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a550295306240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,3),false)}

theorem r176 : RobS (insert first (PHP 5 4)) 2 (↑a539492352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a539492352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a539492352 a539492354 (by decide +kernel) (cube_mono a539492354 a137978454170 (by decide +kernel) r125))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a539492352 a539492354 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492354 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a539492352 a539492360 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492360 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a539492352 a539492384 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492384 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a539492352 a539492480 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492480 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a539492352 a539492864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492864 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a539492352 a539494400 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a539494400 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a539492352 a539500544 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539500544 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a539492352 a539525120 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539525120 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a539492352 a552447148160 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a539492352 a539492352 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539492352 a539492352 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539492352 a9171436034 ((2,3),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a539492352 a573046784 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a573046784 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a539492352 a673710080 ((3,1),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a539492352 a539492352 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539492352 a2686976000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686976000 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a539492352 a9129426944 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9129426944 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a539492352 a34899230720 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34899230720) (by decide +kernel) (transport p5_24301 p4_1203 a524810 a34899230720 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a539492352 a137978445824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137978445824 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a539492352 a550295306240 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550295306240 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34209792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false)}

def a34209794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false)}

def a34210304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,0),false)}

def a34211840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a34217984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,0),false)}

def a34242560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,0),false)}

def a8624144384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624187650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a34393948160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,1),false)}

def a137473163264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a549790023680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,3),false)}

theorem r177 : RobS (insert first (PHP 5 4)) 2 (↑a34209792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34209792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34209792 a34209794 (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34209792 a34209794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34209792 a34209800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209800 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34209792 a34209824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209824 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34209792 a34209920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209920 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34209792 a34210304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34210304 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34209792 a34211840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34211840 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34209792 a34217984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34217984 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34209792 a34242560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34242560 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34209792 a34209792 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a34209792 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a551943831680 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34209792 a138019479584 ((2,3),false) (by decide +kernel) (by decide +kernel) r82)
  · exact Or.inl (branch_weaken a34209792 a34209792 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a168427520 ((3,1),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a34209792 a571080704 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a571080704 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a34209792 a2181693440 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181693440 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34209792 a8624144384 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624144384 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34209792 a34393948160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393948160) (by decide +kernel) (transport p5_23401 p4_0123 a524810 a34393948160 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a34209792 a137473163264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473163264 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a34209792 a549790023680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549790023680 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2157969408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false)}

def a2157969410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157969416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157969440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157969536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157969920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157971456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((3,3),false)}

def a2157977600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((3,3),false)}

def a2158002176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((3,3),false)}

def a10747904000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,0),false)}

def a36517707776 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,1),false)}

def a139596922880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,2),false)}

def a457424535680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a551913783296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913810560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r178 : RobS (insert first (PHP 5 4)) 2 (↑a2157969408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2157969408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2157969408 a2157969410 (by decide +kernel) (cube_mono a2157969410 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2157969408 a2157969410 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969410 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2157969408 a2157969416 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969416 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2157969408 a2157969440 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969440 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2157969408 a2157969536 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969536 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a2157969408 a2157969920 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969920 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a2157969408 a2157971456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157971456 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a2157969408 a2157977600 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157977600 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a2157969408 a2158002176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2158002176 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2157969408 a36652320776 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2157969408 a10782048770 ((2,1),false) (by decide +kernel) (by decide +kernel) r83)
  · exact Or.inl (branch_weaken a2157969408 a2157969408 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2157969408 a2157969408 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2157969408 a2191523840 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2191523840 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2157969408 a2292187136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2292187136 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2157969408 a37054578688 ((3,2),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a2157969408 a2157969408 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2157969408 a10747904000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10747904000 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2157969408 a36517707776 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36517707776) (by decide +kernel) (transport p5_23401 p4_3210 a2097674 a36517707776 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2157969408 a139596922880 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139596922880 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2157969408 a551913783296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551913783296 a551913816170 (by decide +kernel) r121))

def a547356672 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false)}

def a547356674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,2),false)}

def a547356680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,2),false)}

def a547356704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,2),false)}

def a547356800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,2),false)}

def a547357184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((3,2),false)}

def a547358720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((3,2),false)}

def a547364864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((3,2),false)}

def a547389440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((3,2),false)}

def a9137291264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a34907095040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,1),false)}

def a137986310144 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a137986349600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a550303170560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,3),false)}

theorem r179 : RobS (insert first (PHP 5 4)) 2 (↑a547356672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a547356672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a547356672 a547356674 (by decide +kernel) (cube_mono a547356674 a137986318490 (by decide +kernel) r122))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a547356672 a547356674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356674 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a547356672 a547356680 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356680 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a547356672 a547356704 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356704 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a547356672 a547356800 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356800 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a547356672 a547357184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a547357184 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a547356672 a547358720 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a547358720 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a547356672 a547364864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547364864 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a547356672 a547389440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a547389440 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a547356672 a35041708040 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a547356672 a9171436034 ((2,1),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a547356672 a547356672 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a547356672 a547356672 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a547356672 a580911104 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a580911104 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a547356672 a681574400 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a681574400 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a547356672 a547356672 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a547356672 a37054578688 ((3,3),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a547356672 a9137291264 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9137291264 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a547356672 a34907095040 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34907095040) (by decide +kernel) (transport p5_23401 p4_2310 a2097674 a34907095040 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a547356672 a137986310144 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137986310144 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a547356672 a550303170560 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550303170560 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2156003328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false)}

def a2156003330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156005376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156011520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156036096 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((3,3),false)}

def a10745937920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,0),false)}

def a36515741696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,1),false)}

def a37052612608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a139594956800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,2),false)}

def a551911817216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911844480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r180 : RobS (insert first (PHP 5 4)) 2 (↑a2156003328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2156003328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2156003328 a2156003330 (by decide +kernel) (cube_mono a2156003330 a45793542658 (by decide +kernel) r86))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2156003328 a2156003330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003330 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a2156003328 a2156003336 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003336 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2156003328 a2156003360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003360 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2156003328 a2156003456 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003456 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a2156003328 a2156003840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003840 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a2156003328 a2156005376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156005376 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a2156003328 a2156011520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156011520 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2156003328 a2156036096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156036096 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a174493147168 ((2,1),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a2156003328 a36652320776 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a2189557760 ((3,0),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a2156003328 a2290221056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290221056 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a2156003328 a37052612608 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052612608 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a10745937920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745937920 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a2156003328 a36515741696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36515741696) (by decide +kernel) (transport p5_23401 p4_3012 a2097674 a36515741696 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2156003328 a139594956800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594956800 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2156003328 a551911817216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911817216 a551911850090 (by decide +kernel) r127))

def a539099136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false)}

def a539099138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,2),false)}

def a539099144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,2),false)}

def a539099168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,2),false)}

def a539099264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,2),false)}

def a539099648 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((3,2),false)}

def a539101184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((3,2),false)}

def a539107328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((3,2),false)}

def a539131904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((3,2),false)}

def a9129033728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,0),false)}

def a34898837504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,1),false)}

def a137978052608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978092064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a550294913024 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,3),false)}

def a661964070944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r181 : RobS (insert first (PHP 5 4)) 2 (↑a539099136 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a539099136 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a539099136 a539099138 (by decide +kernel) (cube_mono a539099138 a137978060954 (by decide +kernel) r128))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a539099136 a539099138 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099138 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a539099136 a539099144 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099144 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a539099136 a539099168 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099168 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a539099136 a539099264 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099264 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a539099136 a539099648 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099648 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a539099136 a539101184 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a539101184 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a539099136 a539107328 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539107328 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a539099136 a539131904 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539131904 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a539099136 a539099136 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539099136 a552447148160 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a539099136 a539099136 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539099136 a35041708040 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a539099136 a572653568 ((3,0),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a539099136 a673316864 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a673316864 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a539099136 a539099136 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539099136 a2686582784 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686582784 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a539099136 a9129033728 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9129033728 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a539099136 a34898837504 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34898837504) (by decide +kernel) (transport p5_23401 p4_2013 a2097674 a34898837504 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a539099136 a137978052608 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137978052608 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a539099136 a550294913024 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294913024 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a42074112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false)}

def a42074114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((3,0),false)}

def a42076160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((3,0),false)}

def a42082304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((3,0),false)}

def a42106880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((3,0),false)}

def a8632008704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a8632051970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a34401812480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,1),false)}

def a137481027584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a549797888000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,3),false)}

theorem r182 : RobS (insert first (PHP 5 4)) 2 (↑a42074112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42074112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42074112 a42074114 (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42074112 a42074114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a42074112 a42074120 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074120 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a42074112 a42074144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074144 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a42074112 a42074240 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074240 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a42074112 a42074624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074624 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a42074112 a42076160 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42076160 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a42074112 a42082304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42082304 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a42074112 a42106880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42106880 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a42074112 a42074112 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a138019479584 ((2,1),false) (by decide +kernel) (by decide +kernel) r82)
  · exact Or.inl (branch_weaken a42074112 a34538391560 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42074112 a42074112 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a42074112 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a176291840 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176291840 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42074112 a578945024 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a578945024 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a42074112 a2189557760 ((3,3),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a42074112 a8632008704 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8632008704 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a42074112 a34401812480 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34401812480) (by decide +kernel) (transport p5_23401 p4_0312 a2097674 a34401812480 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a42074112 a137481027584 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481027584 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a42074112 a549797888000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797888000 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a35782656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false)}

def a35782658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,0),false)}

def a35782664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,0),false)}

def a35782688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,0),false)}

def a35782784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,0),false)}

def a35783168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((3,0),false)}

def a35784704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((3,0),false)}

def a35790848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((3,0),false)}

def a35815424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((3,0),false)}

def a8625717248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8625760514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a34395521024 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,1),false)}

def a137474736128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,2),false)}

def a549791596544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,3),false)}

theorem r183 : RobS (insert first (PHP 5 4)) 2 (↑a35782656 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35782656 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35782656 a35782658 (by decide +kernel) (cube_mono a35782658 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35782656 a35782658 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782658 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a35782656 a35782664 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782664 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35782656 a35782688 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782688 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35782656 a35782784 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782784 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35782656 a35783168 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35783168 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35782656 a35784704 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35784704 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a35782656 a35790848 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35790848 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a35782656 a35815424 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35815424 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a35782656 a35782656 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35782656 a551943831680 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a35782656 a35782656 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35782656 a34538391560 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a35782656 a35782656 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35782656 a170000384 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a170000384 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35782656 a572653568 ((3,2),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a35782656 a2183266304 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183266304 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35782656 a8625717248 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625717248 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a35782656 a34395521024 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34395521024) (by decide +kernel) (transport p5_23401 p4_0213 a2097674 a34395521024 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a35782656 a137474736128 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474736128 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35782656 a549791596544 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791596544 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a687203155968 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,2),false),((4,3),false)}

def a687203155970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203155976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203156000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203156096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203156480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203158016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203164160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203188736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203287040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,2),false),((4,3),false)}

def a687203680256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,2),false),((4,3),false)}

def a687236710400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,2),false),((4,3),false)}

def a687337373696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,2),false),((4,3),false)}

def a725891547650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r184 : RobS (insert first (PHP 5 4)) 2 (↑a687203155968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687203155968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687203155968 a687203155970 (by decide +kernel) (cube_mono a687203155970 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687203155968 a687203155970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155970 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687203155968 a687203155976 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155976 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687203155968 a687203156000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156000 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687203155968 a687203156096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156096 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687203155968 a687203156480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156480 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687203155968 a687203158016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203158016 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687203155968 a687203164160 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203164160 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a687203155968 a687203188736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203188736 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687203155968 a687203287040 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203287040 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a687203155968 a687203680256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203680256 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a687203155968 a687205253120 ((2,2),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a687203155968 a687203155968 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687203155968 a687236710400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687236710400 a725891547650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725891547650) (by decide +kernel) (transport p5_42013 p4_3120 a551911719530 a725891547650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687203155968 a687337373696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687337373696 a713107703816 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a687203155968 a687740026880 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687740026880 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a687203155968 a689350639616 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689350639616 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687203155968 a713107703816 ((4,0),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a687203155968 a725891547650 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725891547650) (by decide +kernel) (transport p5_42013 p4_3120 a551911719530 a725891547650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687203155968 a687203155968 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687203155968 a687203155968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558354137088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false),((4,3),false)}

def a558354137090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354137096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354137120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354137216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354137600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354139136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354145280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354169856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354661376 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,0),false),((4,3),false)}

def a558356234240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,0),false),((4,3),false)}

def a558488354816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558891008000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,0),false),((4,3),false)}

def a661972328480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r185 : RobS (insert first (PHP 5 4)) 2 (↑a558354137088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558354137088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558354137088 a558354137090 (by decide +kernel) (cube_mono a558354137090 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558354137088 a558354137090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137090 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558354137088 a558354137096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137096 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558354137088 a558354137120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137120 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558354137088 a558354137216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137216 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558354137088 a558354137600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137600 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558354137088 a558354139136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354139136 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558354137088 a558354145280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354145280 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a558354137088 a558354169856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354169856 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558354137088 a558354268160 ((2,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a558354137088 a558354661376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354661376 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a558354137088 a558356234240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558356234240 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a558354137088 a558354137088 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354137088 a558387691520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558387691520 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a558354137088 a558488354816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558488354816 a713107703816 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a558354137088 a558891008000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558891008000 a661972328480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558354137088 a560501620736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560501620736 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558354137088 a558354137088 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354137088 a661972328480 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558354137088 a713107703816 ((4,2),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a558354137088 a558354137088 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8396810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false)}

def a9135194112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,0),false)}

def a9135194114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135196160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135202304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135226880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135325184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135718400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9269411840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a43494932480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,0),false),((4,1),false)}

def a45642416128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r186 : RobS (insert first (PHP 5 4)) 2 (↑a9135194112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9135194112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9135194112 a9135194114 (by decide +kernel) (cube_mono a9135194114 a45793542658 (by decide +kernel) r86))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9135194112 a9135194114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194114 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a9135194112 a9135194120 ((0,1),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a9135194112 a9135194144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194144 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9135194112 a9135194240 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194240 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9135194112 a9135194624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194624 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a9135194112 a9135196160 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9135194120 a9135196160 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a9135194112 a9135202304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135202304 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9135194112 a9135226880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135226880 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34102 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9135194112 a9135325184 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135325184 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a9135194112 a9135718400 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135718400 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9135194112 a9137291264 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9137291264 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9135194112 a9135194112 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194112 a9168748544 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9168748544 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a9135194112 a9269411840 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9269411840 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a9135194112 a9135194112 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194112 a45642416128 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a45642416128 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a9135194112 a9135194112 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194112 a43494932480 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43494932480) (by decide +kernel) (transport p5_43201 p4_0123 a8396810 a43494932480 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a9135194112 a146574147584 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146574147584 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a9135194112 a558891008000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558891008000 a661972328480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661972328480) (by decide +kernel) (transport p5_42013 p4_3012 a551911719530 a661972328480 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a37052481536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052481538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052481544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052481568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052481664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052482048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052483584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052489728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052514304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem r187 : RobS (insert first (PHP 5 4)) 2 (↑a37052481536 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a37052481536 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a37052481536 a37052481538 (by decide +kernel) (cube_mono a37052481538 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a37052481536 a37052481538 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481538 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a37052481536 a37052481544 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481544 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a37052481536 a37052481568 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481568 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a37052481536 a37052481664 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481664 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a37052481536 a37052482048 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052482048 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a37052481536 a37052483584 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052483584 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a37052481536 a37052489728 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052489728 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a37052481536 a37052514304 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052514304 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a37052481536 a37052612608 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052612608 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a37052481536 a37053005824 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a37053005824 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a37052481536 a37054578688 ((2,2),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a37052481536 a37052481536 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37052481536 a37153671176 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37153671176) (by decide +kernel) (transport p5_32014 p4_3021 a551911719530 a37153671176 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a37052481536 a45793542658 ((3,1),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a37052481536 a37052481536 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37052481536 a37052481536 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37052481536 a45642416128 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a45642416128 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a37052481536 a37052481536 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37052481536 a174491435008 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a174491435008 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a37052481536 a586808295424 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586808295424 a586808328298 (by decide +kernel) r96))

def a137581559808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,2),false)}

def a137581559816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581560320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581561856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581568000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581592576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581690880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137583656960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137615114240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a146171494400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a171941298176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171943790600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

theorem r188 : RobS (insert first (PHP 5 4)) 2 (↑a137581559808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137581559808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137581559808 a137581559810 (by decide +kernel) r38)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137581559808 a137581559810 ((0,0),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a137581559808 a137581559816 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559816 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581559840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559840 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137581559808 a137581559936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559936 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581560320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137581559810 a137581560320 (by decide +kernel) (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a137581559808 a137581561856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581561856 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24103 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581568000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581568000 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137581559808 a137581592576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581592576 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34102 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581690880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581690880 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137581559808 a137582084096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137582084096 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137581559808 a137583656960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137583656960 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a137615114240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137615114240 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a138118430720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138118430720 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a137581559808 a139729043456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139729043456 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137581559808 a146171494400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146171494400 a713107703816 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a137581559808 a171941298176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171941298176) (by decide +kernel) (transport p5_43201 p4_1230 a2097674 a171941298176 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137581559808 a137581559808 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559808 a687337373696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687337373696 a713107703816 (by decide +kernel) r85))

def a137480896512 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,2),false)}

def a137480896514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480897024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480898560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480904704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480929280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,0),false),((4,2),false)}

def a137481420800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137482993664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a171840634880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false),((4,2),false)}

theorem r189 : RobS (insert first (PHP 5 4)) 2 (↑a137480896512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137480896512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137480896512 a137480896514 (by decide +kernel) (cube_mono a137480896514 a146073518594 (by decide +kernel) r90))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137480896512 a137480896514 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896514 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137480896512 a137480896520 ((0,1),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a137480896512 a137480896544 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896544 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137480896512 a137480896640 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896640 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a137480897024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480897024 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137480896512 a137480898560 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137480896520 a137480898560 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a137480896512 a137480904704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480904704 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137480896512 a137480929280 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480929280 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34102 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a137481027584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481027584 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137480896512 a137481420800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481420800 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137480896512 a137482993664 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137482993664 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a137615114240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137615114240 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a138017767424 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138017767424 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a137480896512 a139628380160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139628380160 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a146070831104 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146070831104 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137480896512 a171840634880 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171840634880) (by decide +kernel) (transport p5_43201 p4_1203 a8396810 a171840634880 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a687236710400 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687236710400 a725891547650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725891547650) (by decide +kernel) (transport p5_42013 p4_3120 a551911719530 a725891547650 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8732540928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false)}

def a8732540930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732540936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732541056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732541440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732542976 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732549120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732573696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732672000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a8734638080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a43092279296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43094771720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

theorem r190 : RobS (insert first (PHP 5 4)) 2 (↑a8732540928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8732540928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8732540928 a8732540930 (by decide +kernel) (cube_mono a8732540930 a45793542658 (by decide +kernel) r86))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8732540928 a8732540930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540930 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8732540928 a8732540936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540936 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8732540928 a8732540960 ((0,2),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a8732540928 a8732541056 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732541056 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8732540928 a8732541440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732541440 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8732540928 a8732542976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732542976 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24103 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8732540928 a8732549120 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8732540960 a8732549120 (by decide +kernel) (by decide +kernel) r37))
  · exact Or.inl (branch_weaken a8732540928 a8732573696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732573696 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34102 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8732540928 a8732672000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732672000 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8732540928 a8733065216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8733065216 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8732540928 a8734638080 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8734638080 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8732540928 a8732540928 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540928 a8766095360 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8766095360 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8732540928 a8732540928 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540928 a9269411840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9269411840 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8732540928 a10880024576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10880024576 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8732540928 a8732540928 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540928 a43092279296 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43092279296) (by decide +kernel) (transport p5_43201 p4_1032 a2097674 a43092279296 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8732540928 a146171494400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146171494400 a713107703816 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a8732540928 a558488354816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558488354816 a713107703816 (by decide +kernel) r85))

def a687196864512 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,2),false),((4,3),false)}

def a687196864514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196864520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196864544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196864640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196865024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196866560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196872704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196897280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,2),false),((4,3),false)}

def a687196995584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,2),false),((4,3),false)}

def a687197388800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,2),false),((4,3),false)}

def a687230418944 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,2),false),((4,3),false)}

def a687331082240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,2),false),((4,3),false)}

def a725885256194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r191 : RobS (insert first (PHP 5 4)) 2 (↑a687196864512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687196864512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687196864512 a687196864514 (by decide +kernel) (cube_mono a687196864514 a687733743770 (by decide +kernel) r104))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687196864512 a687196864514 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864514 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687196864512 a687196864520 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864520 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687196864512 a687196864544 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864544 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687196864512 a687196864640 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864640 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687196864512 a687196865024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196865024 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687196864512 a687196866560 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196866560 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687196864512 a687196872704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196872704 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687196864512 a687196897280 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196897280 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687196864512 a687196995584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196995584 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687196864512 a687197388800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687197388800 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687196864512 a687196864512 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687196864512 a687205253120 ((2,3),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a687196864512 a687230418944 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687230418944 a725885256194 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725885256194) (by decide +kernel) (transport p5_42013 p4_2130 a551911719530 a725885256194 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687196864512 a687331082240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687331082240 a713101412360 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a687196864512 a687733735424 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687733735424 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687196864512 a689344348160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689344348160 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687196864512 a713101412360 ((4,0),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a687196864512 a725885256194 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725885256194) (by decide +kernel) (transport p5_42013 p4_2130 a551911719530 a725885256194 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687196864512 a687196864512 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687196864512 a687196864512 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r191

end RUPResearch.KernelDominance7
