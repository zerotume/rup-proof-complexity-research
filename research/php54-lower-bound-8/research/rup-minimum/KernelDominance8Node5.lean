import KernelDominance8Node4

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8396810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false)}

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

def a138017767424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a146070831104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146073518594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a171840634880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a687236710400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,2),false),((4,3),false)}

def a725891547650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r80 : RobS (insert first (PHP 5 4)) 2 (↑a137480896512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137480896512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137480896512 a137480896514 (by decide +kernel) (cube_mono a137480896514 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137480896512 a137480896514 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896514 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137480896512 a137480896520 ((0,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a137480896512 a137480896544 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896544 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137480896512 a137480896640 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896640 a457455992960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457455992960) (by decide +kernel) (transport p5_43012 p4_0213 a551911719530 a457455992960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a137480897024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480897024 a146073518594 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137480896512 a137480898560 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137480896520 a137480898560 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a137480896512 a137480904704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480904704 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137480896512 a137480929280 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480929280 a457455992960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457455992960) (by decide +kernel) (transport p5_43102 p4_0213 a551911719530 a457455992960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a137481027584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481027584 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a137481420800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481420800 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137480896512 a137482993664 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137482993664 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a137615114240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137615114240 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137480896512 a138017767424 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138017767424) (by decide +kernel) (transport p5_34201 p4_2031 a2097674 a138017767424 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137480896512 a139628380160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139628380160 a174392877088 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a137480896512 a146070831104 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146070831104 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137480896512 a171840634880 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171840634880) (by decide +kernel) (transport p5_43201 p4_1203 a8396810 a171840634880 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137480896512 a137480896512 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896512 a687236710400 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687236710400 a725891547650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725891547650) (by decide +kernel) (transport p5_42013 p4_3210 a551911719530 a725891547650 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549789892608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,3),false)}

def a549789892610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789893120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789894656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789900800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789925376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false),((4,3),false)}

def a549791989760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a550326763520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a558379827200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a584149630976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false),((4,3),false)}

def a687228846080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,2),false),((4,3),false)}

def a713132869640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a725883683330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r81 : RobS (insert first (PHP 5 4)) 2 (↑a549789892608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549789892608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789892608 a549789892610 (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789892608 a549789892610 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41)))
  · exact Or.inl (branch_weaken a549789892608 a549789892616 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892616 a713132869640 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a148614684704 a713132869640 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a549789892608 a549789892640 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10739515400 a549789892640 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a549789892608 a549789892736 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892736 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789893120 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789893120 a558390379010 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41)))
  · exact Or.inl (branch_weaken a549789892608 a549789894656 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789894656 a713132869640 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a148614684704 a713132869640 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a549789892608 a549789900800 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a10739515400 a549789900800 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a549789892608 a549789925376 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789925376 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23104 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549790023680 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549790023680 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892608 a549791989760 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791989760 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549798281216 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549798281216 a558390379010 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41)))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892608 a549924110336 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549924110336 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a550326763520 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550326763520) (by decide +kernel) (transport p5_32401 p4_0213 a8396810 a550326763520 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549789892608 a551937376256 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551937376256 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a558379827200 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379827200 a558390379010 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41)))
  · exact Or.inl (branch_weaken a549789892608 a584149630976 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584149630976) (by decide +kernel) (transport p5_42301 p4_1302 a2097674 a584149630976 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549789892608 a687228846080 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228846080 a725883683330 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883683330) (by decide +kernel) (transport p5_42013 p4_1230 a551911719530 a725883683330 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a139586961408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,2),false)}

def a139586961416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586963456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586969600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586994176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139587092480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139589058560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a139620515840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a140123832320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176896000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946699776 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a457422962816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a689342775296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689349230720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r82 : RobS (insert first (PHP 5 4)) 2 (↑a139586961408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586961408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586961408 a139586961410 (by decide +kernel) r18)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586961408 a139586961410 ((0,0),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a139586961408 a139586961416 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961416 a715246798856 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a689780564000 a715246798856 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a139586961408 a139586961440 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961440 a140133408800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140133408800) (by decide +kernel) (transport p5_23014 p4_3012 a551911719530 a140133408800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586961536 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961536 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586961920 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586961410 a139586961920 (by decide +kernel) (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a139586961408 a139586963456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586963456 a715246798856 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a689780564000 a715246798856 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a139586961408 a139586969600 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586969600 a140133408800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140133408800) (by decide +kernel) (transport p5_23104 p4_3012 a551911719530 a140133408800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586994176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586994176 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24103 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139587092480 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139587092480 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a139589058560 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139589058560 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139595350016 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139595350016 a140133408800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140133408800) (by decide +kernel) (transport p5_23014 p4_3012 a551911719530 a140133408800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139620515840 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620515840 a140025274400 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a139586961408 a139721179136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139721179136 a140025274400 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a139586961408 a140123832320 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140123832320) (by decide +kernel) (transport p5_34201 p4_2310 a2097674 a140123832320 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a148176896000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176896000 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a173946699776 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a173946699776) (by decide +kernel) (transport p5_42301 p4_1230 a2097674 a173946699776 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a689342775296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342775296 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549890162688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,3),false)}

def a549890162690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890163200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890164736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890170880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890195456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549892259840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549898551296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a550427033600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a558480097280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a584249901056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a584260651016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a687329116160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

def a726017376770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r83 : RobS (insert first (PHP 5 4)) 2 (↑a549890162688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890162688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890162688 a549890162690 (by decide +kernel) (cube_mono a549890162690 a726017376770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a726017376770) (by decide +kernel) (transport p5_43012 p4_1230 a551911719530 a726017376770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890162688 a549890162690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162690 a726017376770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a726017376770) (by decide +kernel) (transport p5_43012 p4_1230 a551911719530 a726017376770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162696 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162720 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a139586568200 a549890162720 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a549890162688 a549890162816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890163200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890163200 a726017376770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a726017376770) (by decide +kernel) (transport p5_43102 p4_1230 a551911719530 a726017376770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890164736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890164736 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24103 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890170880 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a139586568200 a549890170880 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a549890162688 a549890195456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890195456 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23104 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162688 a549890686976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890686976 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549892259840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892259840 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549898551296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898551296 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549923717120 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923717120 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162688 a550427033600 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550427033600) (by decide +kernel) (transport p5_32401 p4_1203 a8396810 a550427033600 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549890162688 a552037646336 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037646336 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a558480097280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558480097280 a713099446280 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024881184 a713099446280 (by decide +kernel) (by decide +kernel) r40)))
  · exact Or.inl (branch_weaken a549890162688 a584249901056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584249901056) (by decide +kernel) (transport p5_43201 p4_1302 a2097674 a584249901056 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890162688 a687329116160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687329116160 a713099446280 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024881184 a713099446280 (by decide +kernel) (by decide +kernel) r40)))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a10737942528 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false)}

def a10737942530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737943040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737944576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737950720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737975296 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false),((4,0),false)}

def a10740039680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a11274813440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45097680896 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,1),false)}

def a560493756416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r84 : RobS (insert first (PHP 5 4)) 2 (↑a10737942528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10737942528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737942528 a10737942530 (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r41))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737942528 a10737942530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a10737942528 a10737942536 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942536 a715246798856 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a689780564000 a715246798856 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a10737942528 a10737942560 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549791465480 a10737942560 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a10737942528 a10737942656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942656 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10737943040 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737943040 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a10737942528 a10737944576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737944576 a715246798856 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a689780564000 a715246798856 (by decide +kernel) (by decide +kernel) r36)))
  · exact Or.inl (branch_weaken a10737942528 a10737950720 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a549791465480 a10737950720 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a10737942528 a10737975296 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737975296 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24103 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10738073600 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10738073600 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a10740039680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10740039680 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10746331136 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10746331136 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a10737942528 a10771496960 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771496960 a10782048770 (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a10737942528 a10872160256 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10872160256 a11425939970 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425939970) (by decide +kernel) (transport p5_32014 p4_1230 a551911719530 a11425939970 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a11274813440 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11274813440) (by decide +kernel) (transport p5_34201 p4_2301 a8396810 a11274813440 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a45097680896 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45097680896) (by decide +kernel) (transport p5_42301 p4_1032 a2097674 a45097680896 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a10737942528 a148176896000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176896000 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a560493756416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493756416 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137473032192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,2),false)}

def a137473032194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473034240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473040384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473064960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137475129344 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((4,2),false)}

def a138009903104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a146062966784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a171832770560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false),((4,2),false)}

theorem r85 : RobS (insert first (PHP 5 4)) 2 (↑a137473032192 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137473032192 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137473032192 a137473032194 (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137473032192 a137473032194 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137473032192 a137473032200 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032200 a713132869640 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a148614684704 a713132869640 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a137473032192 a137473032224 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032224 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a137473032320 ((0,3),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a137473032192 a137473032704 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032704 a146073518594 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137473032192 a137473034240 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473034240 a713132869640 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a148614684704 a713132869640 (by decide +kernel) (by decide +kernel) r37)))
  · exact Or.inl (branch_weaken a137473032192 a137473040384 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473040384 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23104 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a137473064960 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137473032320 a137473064960 (by decide +kernel) (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a137473032192 a137473163264 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473163264 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a137475129344 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137475129344 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137473032192 a137481420800 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481420800 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a137607249920 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137607249920 a140025274400 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a137473032192 a138009903104 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138009903104) (by decide +kernel) (transport p5_34201 p4_2013 a2097674 a138009903104 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137473032192 a139620515840 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620515840 a140025274400 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken a137473032192 a146062966784 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062966784 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137473032192 a171832770560 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171832770560) (by decide +kernel) (transport p5_42301 p4_1203 a2097674 a171832770560 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137473032192 a137473032192 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032192 a687228846080 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228846080 a725883683330 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883683330) (by decide +kernel) (transport p5_42013 p4_1230 a551911719530 a725883683330 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137573302272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false)}

def a137573302274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573304320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573310464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573335040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137575399424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a138110173184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720785920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a146163236864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148864369154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a171933040640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a171943790600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

theorem r86 : RobS (insert first (PHP 5 4)) 2 (↑a137573302272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573302272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573302272 a137573302274 (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a148864369154) (by decide +kernel) (transport p5_34012 p4_2130 a551911719530 a148864369154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573302272 a137573302274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a148864369154) (by decide +kernel) (transport p5_34012 p4_2130 a551911719530 a148864369154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573302280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302280 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573302304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302304 a138120142880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23014 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573302400 ((0,3),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a137573302272 a137573302784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302784 a148864369154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a148864369154) (by decide +kernel) (transport p5_34102 p4_2130 a551911719530 a148864369154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573304320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573304320 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24103 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573310464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573310464 a138120142880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23104 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573335040 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573302400 a137573335040 (by decide +kernel) (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a137573826560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573826560 a138120142880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23014 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137575399424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575399424 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137581690880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581690880 a138120142880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23014 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137606856704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606856704 a140024881184 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a138110173184 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138110173184) (by decide +kernel) (transport p5_34201 p4_2103 a2097674 a138110173184 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573302272 a139720785920 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720785920 a140024881184 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a137573302272 a146163236864 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163236864 a713099446280 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024881184 a713099446280 (by decide +kernel) (by decide +kernel) r40)))
  · exact Or.inl (branch_weaken a137573302272 a171933040640 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933040640) (by decide +kernel) (transport p5_43201 p4_1203 a2097674 a171933040640 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a687329116160 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687329116160 a713099446280 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024881184 a713099446280 (by decide +kernel) (by decide +kernel) r40)))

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

def a11425415810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a36641439872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139720654976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,2),false)}

theorem r87 : RobS (insert first (PHP 5 4)) 2 (↑a2281701504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2281701504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701504 a2281701506 (by decide +kernel) (cube_mono a2281701506 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701504 a2281701506 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701506 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2281701512 ((0,1),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a2281701504 a2281701536 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701536 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a2281702016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281702016 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a2281701504 a2281703552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703552 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a2281701504 a2281709696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709696 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a2281701504 a2281734272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734272 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2281832576 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832576 a11425415810 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415810) (by decide +kernel) (transport p5_30124 p4_3120 a551911719530 a11425415810 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2282225792 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225792 a36641966246 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641966246) (by decide +kernel) (transport p5_03124 p4_3021 a551911719530 a36641966246 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2283798656 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798656 a140024750240 (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a2281701504 a2290090112 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090112 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a2281701504 a140024750240 ((3,0),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a11425415810 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415810) (by decide +kernel) (transport p5_30124 p4_3120 a551911719530 a11425415810 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a10871636096 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636096 a11425415810 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415810) (by decide +kernel) (transport p5_30124 p4_3120 a551911719530 a11425415810 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a36641439872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641439872) (by decide +kernel) (transport p5_34012 p4_1302 a524810 a36641439872 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2281701504 a139720654976 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654976 a140024750240 (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a2281701504 a552037515392 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515392 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r43)))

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

def a37145282696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a139619991680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,2),false)}

theorem r88 : RobS (insert first (PHP 5 4)) 2 (↑a2181038208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2181038208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038208 a2181038210 (by decide +kernel) r5)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038208 a2181038210 ((0,0),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a2181038208 a2181038216 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038216 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181038208 a2181038240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038240 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a2181038720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038720 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2181038208 a2181040256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040256 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2181038208 a2181046400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046400 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2181038208 a2181070976 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070976 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a2181169280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169280 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181038208 a2181562496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562496 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a2183135360 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135360 a140024750240 (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a2181038208 a2189426816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426816 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a140024750240 ((3,1),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a2181038208 a37145282696 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a10770972800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972800 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2181038208 a36540776576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36540776576) (by decide +kernel) (transport p5_30412 p4_3012 a2097674 a36540776576 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2181038208 a139619991680 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991680 a140024750240 (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a2181038208 a551936852096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852096 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r44)))

def a137573171328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,2),false)}

def a137573171330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,2),false)}

def a137573171336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,2),false)}

def a137573171360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((4,2),false)}

def a137573171840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false),((4,2),false)}

def a137573173376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false),((4,2),false)}

def a137573179520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false),((4,2),false)}

def a137573204096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573695616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575268480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,2),false)}

def a137606725760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138110042240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112147610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a146163105920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a171932909696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933436070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a687328985216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,2),false),((4,3),false)}

def a713099315336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r89 : RobS (insert first (PHP 5 4)) 2 (↑a137573171328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573171328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171328 a137573171330 (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171328 a137573171330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573171336 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171336 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573171360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171360 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a137573171840 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573203970 a137573171840 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a137573171328 a137573173376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173376 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573179520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179520 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573204096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573204096 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573302400 ((2,0),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a137573171328 a137573695616 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695616 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137575268480 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268480 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137581559936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559936 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137606725760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725760 a140024750240 (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a138110042240 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138110042240) (by decide +kernel) (transport p5_34012 p4_2130 a2097674 a138110042240 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573171328 a139720654976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654976 a140024750240 (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a137573171328 a146163105920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105920 a713099315336 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750240 a713099315336 (by decide +kernel) (by decide +kernel) r45)))
  · exact Or.inl (branch_weaken a137573171328 a171932909696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171932909696) (by decide +kernel) (transport p5_43012 p4_1230 a2097674 a171932909696 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a687328985216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985216 a713099315336 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750240 a713099315336 (by decide +kernel) (by decide +kernel) r45)))

def a137472508032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,2),false)}

def a137472508034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,2),false)}

def a137472508040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((4,2),false)}

def a137472508064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((4,2),false)}

def a137472508544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false),((4,2),false)}

def a137472510080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false),((4,2),false)}

def a137472516224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false),((4,2),false)}

def a137472540800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472639104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((4,2),false)}

def a137474605184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,2),false)}

def a138009378944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011484314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a146062442624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062574249 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a171832246400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a687228321920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,2),false),((4,3),false)}

def a725883159170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r90 : RobS (insert first (PHP 5 4)) 2 (↑a137472508032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137472508032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472508032 a137472508034 (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472508032 a137472508034 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472508040 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508040 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472508064 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508064 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a137472508544 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508544 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a137472508032 a137472510080 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137472540680 a137472510080 (by decide +kernel) (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a137472508032 a137472516224 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516224 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472540800 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472540800 a457455992960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457455992960) (by decide +kernel) (transport p5_43012 p4_0213 a551911719530 a457455992960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472639104 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472639104 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a137472508032 a137473032320 ((2,1),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a137472508032 a137474605184 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605184 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137480896640 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896640 a457455992960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457455992960) (by decide +kernel) (transport p5_43012 p4_0213 a551911719530 a457455992960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a137606725760 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725760 a140024750240 (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a137472508032 a138009378944 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138009378944) (by decide +kernel) (transport p5_34012 p4_2031 a2097674 a138009378944 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137472508032 a139619991680 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991680 a140024750240 (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a137472508032 a146062442624 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442624 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a137472508032 a171832246400 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171832246400) (by decide +kernel) (transport p5_43012 p4_1203 a8396810 a171832246400 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a687228321920 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321920 a725883159170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159170) (by decide +kernel) (transport p5_40123 p4_3210 a551911719530 a725883159170 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2281701384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false)}

def a2281701386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,3),false)}

def a2281701416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,3),false)}

def a2281701896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false),((3,3),false)}

def a2281703432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false),((3,3),false)}

def a2281709576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,3),false)}

def a2281734152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,3),false)}

def a2281832456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,3),false)}

def a2283798536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a10871635976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,0),false)}

def a11425415690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a36641439752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a139720654856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,2),false)}

theorem r91 : RobS (insert first (PHP 5 4)) 2 (↑a2281701384 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2281701384 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701384 a2281701386 (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r43))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701384 a2281701386 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a2281701416 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701416 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a2281701384 a2281701512 ((0,3),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a2281701384 a2281701896 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701896 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281703432 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703432 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281709576 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281734152 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734152 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a2281701384 a2281832456 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832456 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2282225672 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225672 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2283798536 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798536 a140024750120 (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a2281701384 a2290089992 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089992 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a2281701384 a140024750120 ((3,0),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a11425415690 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a10871635976 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635976 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a36641439752 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641439752) (by decide +kernel) (transport p5_30412 p4_1302 a131594 a36641439752 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2281701384 a139720654856 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654856 a140024750120 (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a2281701384 a552037515272 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515272 a552045936746 (by decide +kernel) r43))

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

def a551542620296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r92 : RobS (insert first (PHP 5 4)) 2 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772168 a167772170 (by decide +kernel) r6)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772168 a167772170 ((0,0),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167772168 a167772296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167772168 a167772680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772680 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167774216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774216 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167780360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167804936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167903240 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903240 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167772168 a168296456 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296456 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a169869320 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869320 a140024750120 (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a167772168 a176160776 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160776 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a551542620296 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a140024750120 ((3,3),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a167772168 a8757706760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a167772168 a34527510536 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34527510536) (by decide +kernel) (transport p5_30412 p4_1023 a131594 a34527510536 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a167772168 a137606725640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725640 a140024750120 (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a167772168 a549923586056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586056 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2147483784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false)}

def a2147484296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,3),false)}

def a2147485832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,3),false)}

def a2147491976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147516552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,3),false)}

def a2147614856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,3),false)}

def a2148008072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,3),false)}

def a2149580936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,3),false)}

def a2155872392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,3),false)}

def a2684354696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((3,3),false)}

def a10737418376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,0),false)}

def a36507222152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,1),false)}

def a139586437256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,2),false)}

def a140125413530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a551903297672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,3),false)}

def a551910277256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911713416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

theorem r93 : RobS (insert first (PHP 5 4)) 2 (↑a2147483784 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147483784 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483784 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483784 a140125413530 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a10771104425 ((0,2),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a2147484296 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484296 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a2147483784 a2147485832 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485832 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a2147483784 a2147491976 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491976 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a2147483784 a2147516552 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516552 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a2147614856 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614856 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2147483784 a2148008072 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008072 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a2149580936 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580936 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a2155872392 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872392 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a2147483784 a2181038216 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038216 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2147483784 a2281701512 ((3,1),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a2147483784 a2684354696 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2684354696) (by decide +kernel) (transport p5_03124 p4_3120 a8714 a2684354696 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a2147483784 a2147483784 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483784 a10737418376 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418376 a10771104425 (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a2147483784 a36507222152 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507222152) (by decide +kernel) (transport p5_04312 p4_1302 a524810 a36507222152 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2147483784 a139586437256 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437256 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147483784 a551903297672 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297672 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))

def a134217864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false)}

def a134218376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,1),false)}

def a134219912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,1),false)}

def a134226056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,1),false)}

def a134250632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,1),false)}

def a134348936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false)}

def a134742152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,1),false)}

def a136315016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,1),false)}

def a142606472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,1),false)}

def a671088776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,2),false)}

def a8724152456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,0),false)}

def a34493956232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,1),false)}

def a34494523016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a549890031752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,3),false)}

theorem r94 : RobS (insert first (PHP 5 4)) 2 (↑a134217864 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217864 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217864 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217864 a138112147610 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134217864 a134217864 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a8757838505 ((0,2),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a134217864 a134217864 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a134218376 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218376 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134219912 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219912 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20143 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134226056 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226056 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134250632 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134348936 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348936 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217864 a134742152 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742152 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a136315016 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315016 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a142606472 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606472 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a167772296 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217864 a134217864 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a671088776 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a671088776) (by decide +kernel) (transport p5_30124 p4_1230 a8714 a671088776 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a134217864 a2281701512 ((3,3),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a134217864 a8724152456 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152456 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134217864 a34493956232 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493956232) (by decide +kernel) (transport p5_03412 p4_1302 a131594 a34493956232 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134217864 a137573171336 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171336 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a549890031752 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031752 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549755814024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,3),false)}

def a549755814536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((4,3),false)}

def a549755816072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,3),false)}

def a549755822216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((4,3),false)}

def a549755846792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,3),false)}

def a549755945096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,3),false)}

def a549756338312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,3),false)}

def a549757911176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,3),false)}

def a549764202632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,3),false)}

def a549789368456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((4,3),false)}

def a550292684936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((4,3),false)}

def a558345748616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false),((4,3),false)}

def a558379434665 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a584115552392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false),((4,3),false)}

def a687194767496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,2),false),((4,3),false)}

def a687733743770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r95 : RobS (insert first (PHP 5 4)) 2 (↑a549755814024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814024 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814024 a687733743770 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814024 a558379434665 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47))
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814024 a549755814536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814536 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a549755814024 a549755816072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816072 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a549755814024 a549755822216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822216 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a549755814024 a549755846792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a549755945096 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945096 a558379434665 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a549755814024 a549756338312 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338312 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a549757911176 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911176 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a549764202632 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202632 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a549755814024 a549789368456 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368456 a558379434665 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a549755814024 a549890031752 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031752 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a550292684936 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550292684936) (by decide +kernel) (transport p5_04312 p4_3120 a2097674 a550292684936 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755814024 a551903297672 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297672 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a549755814024 a558345748616 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748616 a558379434665 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a549755814024 a584115552392 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115552392) (by decide +kernel) (transport p5_04123 p4_1302 a2570 a584115552392 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a549755814024 a687194767496 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767496 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r95

end RUPResearch.KernelDominance8
