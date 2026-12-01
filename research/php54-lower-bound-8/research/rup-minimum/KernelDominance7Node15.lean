import KernelDominance7Node14

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a10737418272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,0),false)}

def a10737418280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false),((4,0),false)}

def a10737418400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false),((4,0),false)}

def a10737418784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,3),false),((4,0),false)}

def a10737420320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,3),false),((4,0),false)}

def a10737426464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,3),false),((4,0),false)}

def a10737451040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,3),false),((4,0),false)}

def a10737549344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,0),false)}

def a10745806880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,3),false),((4,0),false)}

def a10871636000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a11274289184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,0),false)}

def a45097156640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r240 : RobS (insert first (PHP 5 4)) 2 (↑a10737418272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10737418272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737418272 a10737418274 (by decide +kernel) (cube_mono a10737418274 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737418272 a10737418274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418274 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a10737418272 a10737418280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418280 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a10737418272 a10737418272 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418272 a10737418400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418400 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10737418272 a10737418784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418784 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10737418272 a10737420320 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10737426440 a10737420320 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a10737418272 a10737426464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737426464 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418272 a10737451040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451040 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a10737418272 a10737549344 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549344 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10737418272 a10737942560 ((2,1),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a10737418272 a10739515424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515424 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418272 a10745806880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806880 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a10737418272 a10770972704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972704 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10737418272 a10871636000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636000 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a10737418272 a11274289184 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289184 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a10737418272 a10737418272 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418272 a10737418272 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418272 a45097156640 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45097156640) (by decide +kernel) (transport p5_40312 p4_0123 a8396810 a45097156640 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a10737418272 a148176371744 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371744 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418272 a560493232160 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232160 a560501653610 (by decide +kernel) r93))

def a2147483808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false)}

def a2147484320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((3,3),false)}

def a2147485856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((3,3),false)}

def a2147492000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147516576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,3),false)}

def a2147614880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,3),false)}

def a2148008096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,3),false)}

def a2149580960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,3),false)}

def a2155872416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,3),false)}

def a36507222176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false),((4,1),false)}

theorem r241 : RobS (insert first (PHP 5 4)) 2 (↑a2147483808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147483808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483808 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483808 a36641966246 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2147483808 a10771104425 ((0,1),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a2147483808 a2147483808 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483808 a2147483808 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483808 a2147484320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484320 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a2147483808 a2147485856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485856 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a2147483808 a2147492000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492000 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a2147483808 a2147516576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516576 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483808 a2147614880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614880 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483808 a2148008096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008096 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483808 a2149580960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580960 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483808 a2155872416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872416 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a2147483808 a2181038240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038240 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483808 a2281701536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701536 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483808 a2684354720 ((3,2),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a2147483808 a2147483808 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483808 a10737418400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418400 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483808 a36507222176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507222176) (by decide +kernel) (transport p5_03412 p4_3210 a2097674 a36507222176 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2147483808 a139586437280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437280 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483808 a551903297696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297696 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))

def a2147483784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false)}

def a2147484296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,3),false)}

def a2147485832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,3),false)}

def a2147491976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147516552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,3),false)}

def a2147614856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,3),false)}

def a2148008072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,3),false)}

def a2149580936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,3),false)}

def a2155872392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,3),false)}

def a10737418376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,0),false)}

def a36507222152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,1),false)}

def a139586437256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,2),false)}

theorem r242 : RobS (insert first (PHP 5 4)) 2 (↑a2147483784 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147483784 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483784 a140125413530 (by decide +kernel) r108)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483784 a140125413530 ((0,0),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a10771104425 ((0,2),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a2147484296 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484296 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2147483784 a2147485832 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485832 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2147483784 a2147491976 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491976 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2147483784 a2147516552 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516552 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a2147614856 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614856 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483784 a2148008072 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008072 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a2149580936 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580936 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147483784 a2155872392 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872392 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a2147483784 a2181038216 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038216 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483784 a2281701512 ((3,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a2147483784 a2684354696 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354696 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a10737418376 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418376 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2147483784 a36507222152 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507222152) (by decide +kernel) (transport p5_04312 p4_1302 a524810 a36507222152 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2147483784 a139586437256 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437256 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147483784 a551903297672 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297672 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))

def a2147483778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false)}

def a2147484290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,3),false)}

def a2147485826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,3),false)}

def a2147491970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147516546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,3),false)}

def a2147614850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,3),false)}

def a2148008066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,3),false)}

def a2149580930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,3),false)}

def a2155872386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,3),false)}

def a36507222146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,1),false)}

def a139586437250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,2),false)}

theorem r243 : RobS (insert first (PHP 5 4)) 2 (↑a2147483778 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147483778 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483778 a140125413530 (by decide +kernel) r108)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483778 a2147483778 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483778 a140125413530 ((0,1),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a2147483778 a36641966246 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2147483778 a2147483778 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483778 a2147484290 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484290 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147483778 a2147485826 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485826 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147483778 a2147491970 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491970 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147483778 a2147516546 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516546 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483778 a2147614850 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614850 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483778 a2148008066 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008066 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483778 a2149580930 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580930 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147483778 a2155872386 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872386 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a2147483778 a2181038210 ((3,0),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a2147483778 a2281701506 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701506 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483778 a2684354690 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354690 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147483778 a2147483778 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483778 a10737418370 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418370 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483778 a36507222146 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507222146) (by decide +kernel) (transport p5_03412 p4_3012 a2097674 a36507222146 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2147483778 a139586437250 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437250 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2147483778 a551903297666 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297666 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))

def a139586437128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,2),false)}

def a139586437130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,2),false)}

def a139586437640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,3),false),((4,2),false)}

def a139586439176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false),((4,2),false)}

def a139586445320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,2),false)}

def a139586469896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,3),false),((4,2),false)}

def a139588534280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a139594825736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a139619991560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720654856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a148176371720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946175496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a457422438536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r244 : RobS (insert first (PHP 5 4)) 2 (↑a139586437128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586437128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586437128 a139586437130 (by decide +kernel) (cube_mono a139586437130 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586437128 a139586437130 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437130 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586437128 a139586437128 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437128 a139586437160 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437160 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586437128 a139586437256 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437256 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a139586437128 a139586437640 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586439170 a139586437640 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a139586437128 a139586439176 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586439176 a174584236040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34012 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a139586445320 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445320 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a139586437128 a139586469896 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469896 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586437128 a139586568200 ((2,0),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a139586437128 a139586961416 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961416 a174584236040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34012 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a139588534280 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534280 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a139586437128 a139594825736 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825736 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586437128 a139619991560 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991560 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a139720654856 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654856 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a140123308040 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308040 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a139586437128 a139586437128 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437128 a148176371720 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371720 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437128 a173946175496 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a173946175496) (by decide +kernel) (transport p5_40312 p4_1230 a2097674 a173946175496 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a139586437128 a139586437128 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437128 a689342251016 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251016 a689350672490 (by decide +kernel) r92))

def a139586437122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,2),false)}

def a139586437634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false),((4,2),false)}

def a139586445314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,2),false)}

def a139586469890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,3),false),((4,2),false)}

def a139588534274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,2),false)}

def a139594825730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,3),false),((4,2),false)}

def a139619991554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720654850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a173946175490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r245 : RobS (insert first (PHP 5 4)) 2 (↑a139586437122 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586437122 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586437122 a139586437130 (by decide +kernel) (cube_mono a139586437130 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586437122 a139586437122 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437122 a139586437130 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437130 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586437122 a139586437154 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437154 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586437122 a139586437250 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437250 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a139586437122 a139586437634 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437634 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a139586437122 a139586439170 ((1,1),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a139586437122 a139586445314 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445314 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a139586437122 a139586469890 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469890 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586437122 a139586568194 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568194 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a139586437122 a139586961410 ((2,1),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a139586437122 a139588534274 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534274 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a139586437122 a139594825730 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825730 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586437122 a139619991554 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991554 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437122 a139720654850 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654850 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437122 a140123308034 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308034 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a139586437122 a139586437122 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437122 a148176371714 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371714 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586437122 a173946175490 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a173946175490) (by decide +kernel) (transport p5_40312 p4_1203 a8396810 a173946175490 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a139586437122 a139586437122 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437122 a689342251010 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251010 a689350672490 (by decide +kernel) r92))

def a10737418248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false)}

def a10737418760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,3),false),((4,0),false)}

def a10737420296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false),((4,0),false)}

def a10737451016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,3),false),((4,0),false)}

def a10737549320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,0),false)}

def a10745806856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,3),false),((4,0),false)}

def a10871635976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,0),false)}

def a11274289160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45097156616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r246 : RobS (insert first (PHP 5 4)) 2 (↑a10737418248 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10737418248 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737418248 a10737418250 (by decide +kernel) (cube_mono a10737418250 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737418248 a10737418250 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418250 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a10737418248 a10737418248 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418248 a10737418280 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418280 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a10737418248 a10737418376 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418376 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10737418248 a10737418760 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418760 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10737418248 a10737420296 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737420296 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418248 a10737426440 ((1,2),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a10737418248 a10737451016 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451016 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a10737418248 a10737549320 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549320 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10737418248 a10737942536 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942536 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418248 a10739515400 ((2,2),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a10737418248 a10745806856 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806856 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a10737418248 a10770972680 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972680 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10737418248 a10871635976 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635976 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a10737418248 a11274289160 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289160 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a10737418248 a10737418248 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418248 a10737418248 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418248 a45097156616 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45097156616) (by decide +kernel) (transport p5_40312 p4_1032 a2097674 a45097156616 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a10737418248 a148176371720 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371720 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737418248 a560493232136 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232136 a560501653610 (by decide +kernel) r93))

def a2281701384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false)}

def a2281701386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,3),false)}

def a2281701416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,3),false)}

def a2281701896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false),((3,3),false)}

def a2281703432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false),((3,3),false)}

def a2281709576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,3),false)}

def a2281734152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,3),false)}

def a2281832456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,3),false)}

def a2283798536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a36641439752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,1),false)}

theorem r247 : RobS (insert first (PHP 5 4)) 2 (↑a2281701384 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2281701384 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701384 a2281701386 (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r94))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701384 a2281701386 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a2281701416 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701416 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a2281701384 a2281701512 ((0,3),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a2281701384 a2281701896 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701896 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281703432 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703432 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281709576 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281734152 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734152 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a2281701384 a2281832456 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832456 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a2281701384 a2282225672 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225672 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2283798536 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798536 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2290089992 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089992 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a2281701384 a140024750120 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a11425415690 ((3,2),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a10871635976 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635976 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a2281701384 a36641439752 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641439752) (by decide +kernel) (transport p5_30412 p4_1302 a131594 a36641439752 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2281701384 a139720654856 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654856 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a552037515272 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515272 a552045936746 (by decide +kernel) r94))

def a671088648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false)}

def a671088650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,2),false)}

def a671088776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,2),false)}

def a671089160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false),((3,2),false)}

def a671090696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false),((3,2),false)}

def a671096840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,2),false)}

def a671121416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,2),false)}

def a671219720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,2),false)}

def a679477256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261023240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,0),false)}

def a35030827016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a550426902536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,3),false)}

theorem r248 : RobS (insert first (PHP 5 4)) 2 (↑a671088648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a671088648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088648 a671088650 (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088648 a671088650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a671088648 a671088648 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a671088680 ((0,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a671088648 a671088776 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088776 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a671088648 a671089160 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671089160 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671090696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090696 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671096840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671096840 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a671088648 a671121416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121416 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671219720 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219720 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a671088648 a671612936 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612936 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a673185800 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185800 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a671088648 a679477256 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477256 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a551542620296 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a671088648 a671088648 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a671088648 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a11425415690 ((3,3),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a671088648 a9261023240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023240 a11425415690 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a671088648 a35030827016 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35030827016) (by decide +kernel) (transport p5_30412 p4_1203 a131594 a35030827016 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a671088648 a138110042120 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042120 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a671088648 a550426902536 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902536 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a167772168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false)}

def a167772200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((3,1),false)}

def a167772296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((3,1),false)}

def a167772680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,1),false)}

def a169869320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a34527510536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606725640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923586056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r249 : RobS (insert first (PHP 5 4)) 2 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772168 a167772170 (by decide +kernel) r19)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772168 a167772170 ((0,0),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167772168 a167772296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167772168 a167772680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772680 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167774216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774216 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167780360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167804936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167903240 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903240 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167772168 a168296456 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296456 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a169869320 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869320 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a176160776 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160776 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a551542620296 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a140024750120 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a8757706760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a167772168 a34527510536 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34527510536) (by decide +kernel) (transport p5_30412 p4_1023 a131594 a34527510536 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a167772168 a137606725640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725640 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a549923586056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586056 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134217864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false)}

def a134218376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,1),false)}

def a134219912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,1),false)}

def a134226056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,1),false)}

def a134250632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,1),false)}

def a134348936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false)}

def a134742152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,1),false)}

def a136315016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,1),false)}

def a142606472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,1),false)}

def a34493956232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,1),false)}

def a34494523016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r250 : RobS (insert first (PHP 5 4)) 2 (↑a134217864 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217864 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217864 a138112147610 (by decide +kernel) r115)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217864 a138112147610 ((0,0),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a134217864 a134217864 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a8757838505 ((0,2),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a134217864 a134217864 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a134218376 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218376 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134219912 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219912 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134226056 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226056 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217864 a134250632 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134348936 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348936 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134217864 a134742152 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742152 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a136315016 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315016 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217864 a142606472 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606472 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a167772296 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134217864 a134217864 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a671088776 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088776 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217864 a2281701512 ((3,3),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a134217864 a8724152456 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152456 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134217864 a34493956232 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493956232) (by decide +kernel) (transport p5_03412 p4_1302 a131594 a34493956232 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134217864 a137573171336 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171336 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217864 a549890031752 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031752 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134217768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false)}

def a134218280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((3,1),false)}

def a134219816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,1),false)}

def a134225960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,1),false)}

def a134250536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,1),false)}

def a134348840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,1),false)}

def a134742056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,1),false)}

def a136314920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,1),false)}

def a142606376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,1),false)}

def a8724152360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,0),false)}

def a34493956136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,1),false)}

def a34494522920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a549890031656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,3),false)}

theorem r251 : RobS (insert first (PHP 5 4)) 2 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217768 a552045936746 (by decide +kernel) r94)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217768 a552045936746 ((0,0),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a8757838505 ((0,3),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a134217768 a134218280 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218280 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134219816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134225960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225960 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134250536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250536 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134217768 a134348840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348840 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134217768 a134742056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a136314920 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314920 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a142606376 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606376 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134217768 a167772200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134217768 a134217768 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a671088680 ((3,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a134217768 a2281701416 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701416 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134217768 a8724152360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152360 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a134217768 a34493956136 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493956136) (by decide +kernel) (transport p5_03412 p4_1203 a131594 a34493956136 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134217768 a137573171240 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a549890031656 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031656 a552045936746 (by decide +kernel) r94))

def a134217738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false)}

def a134218250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,1),false)}

def a134219786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,1),false)}

def a134225930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,1),false)}

def a134250506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,1),false)}

def a134348810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,1),false)}

def a134742026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,1),false)}

def a136314890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,1),false)}

def a142606346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,1),false)}

def a34493956106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,1),false)}

def a34494522890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137573171210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,2),false)}

def a549890031626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,3),false)}

theorem r252 : RobS (insert first (PHP 5 4)) 2 (↑a134217738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217738 a552045936746 (by decide +kernel) r94)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217738 a134217738 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a134217738 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a552045936746 ((0,2),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a134217738 a138112147610 ((0,3),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a134217738 a134218250 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a134219786 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a134225930 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225930 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217738 a134250506 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134217738 a134348810 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a134742026 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742026 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a136314890 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314890 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217738 a142606346 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134217738 a167772170 ((3,0),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a134217738 a134217738 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a671088650 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217738 a2281701386 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a134217738 a8724152330 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a134217738 a34493956106 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493956106) (by decide +kernel) (transport p5_03412 p4_1023 a131594 a34493956106 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134217738 a137573171210 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a134217738 a549890031626 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) r94))

def a2684354592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false)}

def a2684354594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((3,3),false)}

def a2684354600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((3,3),false)}

def a2684355104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,2),false),((3,3),false)}

def a2684356640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,2),false),((3,3),false)}

def a2684362784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,2),false),((3,3),false)}

def a2684387360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,2),false),((3,3),false)}

def a2684485664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,2),false),((3,3),false)}

def a2684878880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,2),false),((3,3),false)}

def a37044092960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,1),false)}

def a37145282600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

theorem r253 : RobS (insert first (PHP 5 4)) 2 (↑a2684354592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2684354592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2684354592 a2684354594 (by decide +kernel) (cube_mono a2684354594 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2684354592 a2684354594 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354594 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a2684354592 a2684354600 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354600 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a2684354592 a2684354592 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354592 a2684354720 ((0,3),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a2684354592 a2684355104 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684355104 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a2684354592 a2684356640 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356640 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a2684354592 a2684362784 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362784 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2684354592 a2684387360 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387360 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a2684354592 a2684485664 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485664 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2684354592 a2684878880 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878880 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2684354592 a2686451744 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451744 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a2684354592 a37052481568 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37052481568 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a2684354592 a37145282600 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2684354592 a11425415714 ((3,1),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a2684354592 a2684354592 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354592 a2684354592 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354592 a11274289184 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289184 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2684354592 a37044092960 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37044092960) (by decide +kernel) (transport p5_30412 p4_2310 a2097674 a37044092960 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2684354592 a140123308064 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308064 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2684354592 a552440168480 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168480 a586808328298 (by decide +kernel) r96))

def a671088672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false)}

def a671088674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((3,2),false)}

def a671088800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((3,2),false)}

def a671089184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,1),false),((3,2),false)}

def a671090720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,1),false),((3,2),false)}

def a671096864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,1),false),((3,2),false)}

def a671121440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((3,2),false)}

def a671219744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,2),false)}

def a679477280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261023264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,0),false)}

def a35030827040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a550426902560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,3),false)}

theorem r254 : RobS (insert first (PHP 5 4)) 2 (↑a671088672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a671088672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088672 a671088674 (by decide +kernel) (cube_mono a671088674 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088672 a671088674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088674 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088672 a671088680 ((0,1),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a671088672 a671088672 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088672 a671088800 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088800 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088672 a671089184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671089184 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a671088672 a671090720 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090720 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a671088672 a671096864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671096864 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a671088672 a671121440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121440 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a671088672 a671219744 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219744 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a671088672 a671612960 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612960 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088672 a673185824 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185824 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a671088672 a679477280 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477280 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088672 a551542620320 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a671088672 a671088672 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088672 a671088672 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088672 a11425415714 ((3,3),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a671088672 a9261023264 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023264 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a671088672 a35030827040 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35030827040) (by decide +kernel) (transport p5_34012 p4_1203 a524810 a35030827040 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a671088672 a138110042144 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042144 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a671088672 a550426902560 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902560 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2181038082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false)}

def a2181038090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,3),false)}

def a2181038114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,3),false)}

def a2181038594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false),((3,3),false)}

def a2181040130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,3),false)}

def a2181046274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,3),false)}

def a2181070850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,3),false)}

def a2181562370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,3),false)}

def a2183135234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,3),false)}

def a36540776450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,1),false)}

def a37145282570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

theorem r255 : RobS (insert first (PHP 5 4)) 2 (↑a2181038082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2181038082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038082 a2181038090 (by decide +kernel) (cube_mono a2181038090 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038082 a2181038082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038082 a2181038090 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038090 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2181038082 a2181038114 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038114 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2181038082 a2181038210 ((0,3),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a2181038082 a2181038594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038594 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2181038082 a2181040130 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040130 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038082 a2181046274 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046274 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038082 a2181070850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070850 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2181038082 a2181169154 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169154 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2181038082 a2181562370 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562370 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038082 a2183135234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135234 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038082 a2189426690 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426690 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a2181038082 a2181038082 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038082 a140024750114 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181038082 a37145282570 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181038082 a2181038082 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038082 a10770972674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972674 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a2181038082 a36540776450 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36540776450) (by decide +kernel) (transport p5_30412 p4_0312 a2097674 a36540776450 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2181038082 a139619991554 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991554 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038082 a551936851970 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851970 a551945273450 (by decide +kernel) r95))

#print axioms r255

end RUPResearch.KernelDominance7
