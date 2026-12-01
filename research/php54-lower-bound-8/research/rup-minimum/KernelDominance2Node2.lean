import KernelDominance2Node1

namespace RUPResearch.KernelDominance2

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a560493232128 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,3),false)}

def a560493232130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493234176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493240320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493264896 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493363200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493756416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560495329280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560500211840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,0),false),((4,3),false)}

def a560501620736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501648000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560627449856 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a561030103040 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a664111423520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a715246798856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r32 : RobS (insert first (PHP 5 4)) 2 (↑a560493232128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a560493232128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560493232128 a560493232130 (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r17))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560493232128 a560493232130 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a560493232128 a560493232136 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232136 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a560493232128 a560493232160 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232160 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a560493232128 a560493232256 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232256 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a560493232128 a560493232640 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232640 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a560493232128 a560493234176 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493234176 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a560493232128 a560493240320 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493240320 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a560493232128 a560493264896 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493264896 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a560493232128 a560493363200 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493363200 a560500211840 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a560501653610 a560500211840 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a560493232128 a560493756416 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493756416 a560500211840 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a560501653610 a560500211840 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a560493232128 a560495329280 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560495329280 a560500211840 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a560501653610 a560500211840 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a560493232128 a560501620736 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560501620736 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a560493232128 a560526786560 ((3,0),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a560493232128 a560627449856 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560627449856 a561181229570 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a560493232128 a561030103040 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a561030103040 a561181229570 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560493232128 a664111423520 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a664111423520) (by decide +kernel) (transport p5_43012 p4_3012 a551911719530 a664111423520 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a560493232128 a715246798856 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a715246798856) (by decide +kernel) (transport p5_43012 p4_3021 a551911719530 a715246798856 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558379302912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,3),false)}

def a558379302914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379302920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379302944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379303040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379303424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379304960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379311104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379335680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379433984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379477250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379827200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558381400064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558387691520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558390379010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558513520640 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558916173824 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a560132554880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a661997494304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713132869640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r33 : RobS (insert first (PHP 5 4)) 2 (↑a558379302912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558379302912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558379302912 a558379302914 (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558379302912 a558379302914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558379302912 a558379302920 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302920 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a558379302912 a558379302944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302944 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a558379302912 a558379303040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303040 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a558379302912 a558379303424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303424 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a558379302912 a558379304960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379304960 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558379302912 a558379311104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379311104 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558379302912 a558379335680 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379335680 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558379302912 a558379433984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379433984 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a558379302912 a558379827200 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379827200 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a558379434665 a558390379010 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558379302912 a558381400064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558381400064 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a558379434665 a558390379010 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558379302912 a558387691520 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558387691520 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a558379434665 a558390379010 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379302912 a558513520640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558379302912 a558916173824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558916173824 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0213 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558379302912 a560526786560 ((3,3),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379302912 a661997494304 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661997494304) (by decide +kernel) (transport p5_43012 p4_0132 a551911719530 a661997494304 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558379302912 a713132869640 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713132869640) (by decide +kernel) (transport p5_43012 p4_0231 a551911719530 a713132869640 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false)}

def a552037515264 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,3),false)}

def a552037515266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037517312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037523456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037548032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037646336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552038039552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552039612416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552044494976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552045903872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045931136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a586397253632 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689476468736 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689780564000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r34 : RobS (insert first (PHP 5 4)) 2 (↑a552037515264 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a552037515264 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552037515264 a552037515266 (by decide +kernel) (cube_mono a552037515266 a552045936746 (by decide +kernel) r21))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552037515264 a552037515266 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515266 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a552037515264 a552037515272 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515272 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a552037515264 a552037515296 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515296 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a552037515264 a552037515392 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515392 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a552037515264 a552037515776 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515776 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a552037515264 a552037517312 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037517312 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a552037515264 a552037523456 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037523456 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a552037515264 a552037548032 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037548032 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a552037515264 a552037646336 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037646336 a552044494976 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a552045936746 a552044494976 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a552037515264 a552038039552 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552038039552 a552044494976 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a552045936746 a552044494976 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a552037515264 a552039612416 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552039612416 a552044494976 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a552045936746 a552044494976 (by decide +kernel) (by decide +kernel) r21)))
  · exact Or.inl (branch_weaken a552037515264 a552045903872 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552045903872 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a552037515264 a689780564000 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552037515264 a561181229570 ((3,2),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552037515264 a560627449856 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560627449856 a561181229570 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a552037515264 a586397253632 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586397253632) (by decide +kernel) (transport p5_34012 p4_1302 a2570 a586397253632 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a552037515264 a689476468736 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a689476468736) (by decide +kernel) (transport p5_34012 p4_3120 a8714 a689476468736 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551936851968 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,3),false)}

def a551936851970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936851976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936854016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936860160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936884736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936983040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551937376256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551938949120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551943831680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551945240576 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945267840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a586296590336 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901096456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a689375805440 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r35 : RobS (insert first (PHP 5 4)) 2 (↑a551936851968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551936851968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551936851968 a551936851970 (by decide +kernel) (cube_mono a551936851970 a551945273450 (by decide +kernel) r22))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551936851968 a551936851970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851970 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a551936851968 a551936851976 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851976 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a551936851968 a551936852000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852000 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a551936851968 a551936852096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852096 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r22)))
  · exact Or.inl (branch_weaken a551936851968 a551936852480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852480 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r22)))
  · exact Or.inl (branch_weaken a551936851968 a551936854016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936854016 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r22)))
  · exact Or.inl (branch_weaken a551936851968 a551936860160 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936860160 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r22)))
  · exact Or.inl (branch_weaken a551936851968 a551936884736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936884736 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a551936851968 a551936983040 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936983040 a551943831680 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551945273450 a551943831680 (by decide +kernel) (by decide +kernel) r22)))
  · exact Or.inl (branch_weaken a551936851968 a551937376256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551937376256 a551943831680 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551945273450 a551943831680 (by decide +kernel) (by decide +kernel) r22)))
  · exact Or.inl (branch_weaken a551936851968 a551938949120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551938949120 a551943831680 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a551945273450 a551943831680 (by decide +kernel) (by decide +kernel) r22)))
  · exact Or.inl (branch_weaken a551936851968 a551945240576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551945240576 a551945273450 (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551936851968 a689780564000 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551936851968 a586901096456 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551936851968 a560526786560 ((4,0),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a551936851968 a586296590336 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586296590336) (by decide +kernel) (transport p5_34012 p4_3012 a8714 a586296590336 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a551936851968 a689375805440 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a689375805440) (by decide +kernel) (transport p5_34012 p4_3021 a8714 a689375805440 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a10770972672 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false)}

def a10770972674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770973184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770974720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770980864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771005440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771103744 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771147010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771496960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10773069824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10779361280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a45130711040 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735217160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148209926144 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a148614684704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

theorem r36 : RobS (insert first (PHP 5 4)) 2 (↑a10770972672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10770972672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10770972672 a10770972674 (by decide +kernel) (cube_mono a10770972674 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r23)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10770972672 a10770972674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972674 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r23)))
  · exact Or.inl (branch_weaken a10770972672 a10770972680 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972680 a10771104425 (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a10770972672 a10770972704 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972704 a10771104425 (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a10770972672 a10770972800 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972800 a10771104425 (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a10770972672 a10770973184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770973184 a10771104425 (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a10770972672 a10770974720 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770974720 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r23)))
  · exact Or.inl (branch_weaken a10770972672 a10770980864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770980864 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r23)))
  · exact Or.inl (branch_weaken a10770972672 a10771005440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771005440 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r23)))
  · exact Or.inl (branch_weaken a10770972672 a10771103744 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771103744 a10771104425 (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a10770972672 a10771496960 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771496960 a10782048770 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a10771104425 a10782048770 (by decide +kernel) (by decide +kernel) r23)))
  · exact Or.inl (branch_weaken a10770972672 a10773069824 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10773069824 a10782048770 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a10771104425 a10782048770 (by decide +kernel) (by decide +kernel) r23)))
  · exact Or.inl (branch_weaken a10770972672 a10779361280 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10779361280 a10782048770 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a10771104425 a10782048770 (by decide +kernel) (by decide +kernel) r23)))
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a148614684704 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a10770972672 a45735217160 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a45130711040 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45130711040) (by decide +kernel) (transport p5_43012 p4_0132 a8714 a45130711040 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a10770972672 a148209926144 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a148209926144) (by decide +kernel) (transport p5_43012 p4_0231 a8714 a148209926144 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a10770972672 a560526786560 ((4,3),false) (by decide +kernel) (by decide +kernel) r0)

def a8757706752 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false)}

def a8757706754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757707264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757708800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757714944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757739520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757837824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757881090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8758231040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8759803904 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8766095360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768782850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a43117445120 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a146196660224 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

theorem r37 : RobS (insert first (PHP 5 4)) 2 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8757706752 a8757706754 (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8757706752 a8757706754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757706760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8757706752 a8757706784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706784 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8757706752 a8757706880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706880 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8757706752 a8757707264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757707264 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8757706752 a8757708800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757708800 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757714944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757714944 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757739520 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757739520 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757837824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757837824 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8757706752 a8758231040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8758231040 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8757838505 a8768782850 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a8757706752 a8759803904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8759803904 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8757838505 a8768782850 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a8757706752 a8766095360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8766095360 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8757838505 a8768782850 (by decide +kernel) (by decide +kernel) r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a560132554880 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a148614684704 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a43117445120 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43117445120) (by decide +kernel) (transport p5_34012 p4_0123 a2570 a43117445120 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a8757706752 a146196660224 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146196660224) (by decide +kernel) (transport p5_34012 p4_0123 a8714 a146196660224 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a8757706752 a558513520640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a558345748608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,3),false)}

def a558345748616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345748640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345749120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,0),false),((4,3),false)}

def a558345879680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false),((4,3),false)}

def a558346272896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false),((4,3),false)}

def a558354137216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558479966336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false),((4,3),false)}

def a661963940000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713099315336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r38 : RobS (insert first (PHP 5 4)) 2 (↑a558345748608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345748608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748608 a558345748610 (by decide +kernel) r1)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748608 a558345748610 ((0,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a558345748608 a558345748616 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748616 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a558345748608 a558345748640 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748640 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748608 a558345749120 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345749120 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558345750656 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750656 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558345756800 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756800 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558345781376 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781376 a560500211840 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a560501653610 a560500211840 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558345879680 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879680 a560500211840 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a560501653610 a560500211840 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558346272896 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272896 a560500211840 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a560501653610 a560500211840 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558347845760 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845760 a560500211840 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a560501653610 a560500211840 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558354137216 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137216 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558379303040 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303040 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a558345748608 a558479966336 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966336 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558882619520 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619520 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a560493232256 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232256 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748608 a661963940000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748608 a713099315336 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558345748482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,3),false)}

def a558345748490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,3),false)}

def a558345748514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,3),false)}

def a558345748994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false),((4,3),false)}

def a558345879554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false),((4,3),false)}

def a558346272770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false),((4,3),false)}

def a558354137090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558479966210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a661963939874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713099315210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r39 : RobS (insert first (PHP 5 4)) 2 (↑a558345748482 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345748482 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748482 a558345748490 (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r17))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748482 a558345748490 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a558345748482 a558345748514 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748514 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a558345748482 a558345748610 ((0,3),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a558345748482 a558345748994 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748994 a558390379010 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a558379434665 a558390379010 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558345748482 a558345750530 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558345756674 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756674 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558345781250 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781250 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a558345748482 a558345879554 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879554 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558345748482 a558346272770 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272770 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40213 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558347845634 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845634 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40213 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558354137090 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137090 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a558345748482 a558379302914 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r18)))
  · exact Or.inl (branch_weaken a558345748482 a558479966210 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966210 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558882619394 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619394 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a560493232130 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748482 a661963939874 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748482 a713099315210 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

def a549890031752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,3),false)}

def a550292684936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((4,3),false)}

def a551542620296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551903297672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,3),false)}

def a551910277256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911713416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

def a584115552392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false),((4,3),false)}

def a687194767496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,2),false),((4,3),false)}

def a687733743770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r40 : RobS (insert first (PHP 5 4)) 2 (↑a549755814024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814024 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814024 a687733743770 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814024 a558379434665 ((0,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814024 a549755814536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814536 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a549755816072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816072 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a549755822216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822216 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a549755846792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a549755945096 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945096 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a549756338312 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338312 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a549757911176 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911176 a551910277256 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911721066 a551910277256 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a549764202632 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202632 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a549789368456 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368456 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a549755814024 a549890031752 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031752 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a550292684936 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684936 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a551903297672 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297672 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r25)))
  · exact Or.inl (branch_weaken a549755814024 a558345748616 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748616 a558379434665 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken a549755814024 a584115552392 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115552392) (by decide +kernel) (transport p5_04123 p4_1302 a2570 a584115552392 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a549755814024 a687194767496 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687194767496) (by decide +kernel) (transport p5_04123 p4_3120 a8714 a687194767496 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755814018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,3),false)}

def a549755814530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,3),false)}

def a549755816066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,3),false)}

def a549755822210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,3),false)}

def a549755846786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,3),false)}

def a549755945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,3),false)}

def a549756338306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,3),false)}

def a549757911170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,3),false)}

def a549764202626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,3),false)}

def a549789368450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,3),false)}

def a549890031746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,3),false)}

def a550292684930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,3),false)}

def a551542620290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551903297666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,3),false)}

def a551910277250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911713410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

def a584115552386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false),((4,3),false)}

def a584250296486 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a687194767490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,2),false),((4,3),false)}

theorem r41 : RobS (insert first (PHP 5 4)) 2 (↑a549755814018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814018 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814018 a687733743770 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549755814018 a584250296486 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814018 a549755814530 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a549755816066 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a549755822210 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822210 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a549755846786 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a549755945090 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945090 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a549756338306 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338306 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a549757911170 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911170 a551910277250 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a551911719530 a551910277250 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a549764202626 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202626 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a549789368450 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368450 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549890031746 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031746 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a550292684930 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684930 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a551903297666 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297666 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r26)))
  · exact Or.inl (branch_weaken a549755814018 a558345748610 ((4,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a549755814018 a584115552386 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115552386) (by decide +kernel) (transport p5_04123 p4_3012 a8714 a584115552386 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a549755814018 a687194767490 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687194767490) (by decide +kernel) (transport p5_04123 p4_3021 a8714 a687194767490 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8589934722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false)}

def a8589935234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,0),false)}

def a8589936770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,0),false)}

def a8589942914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,0),false)}

def a8589967490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,0),false)}

def a8590065794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,0),false)}

def a8590459010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,0),false)}

def a8592031874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,0),false)}

def a8598323330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,0),false)}

def a8623489154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,0),false)}

def a8623663490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8634565250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8724152450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,0),false)}

def a9126805634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,0),false)}

def a10737418370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,0),false)}

def a42949673090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,1),false)}

def a43084417190 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a146028888194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,2),false)}

def a146567864474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a457422438530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r42 : RobS (insert first (PHP 5 4)) 2 (↑a8589934722 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934722 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934722 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a146567864474 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8589934722 a43084417190 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a8589935234 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623653545 a8634565250 (by decide +kernel) (by decide +kernel) r27)))
  · exact Or.inl (branch_weaken a8589934722 a8589936770 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936770 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8589942914 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942914 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8589967490 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8590065794 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065794 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r27)))
  · exact Or.inl (branch_weaken a8589934722 a8590459010 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04213 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8592031874 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031874 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04213 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8598323330 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323330 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40213 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8623489154 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489154 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r27)))
  · exact Or.inl (branch_weaken a8589934722 a8724152450 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a9126805634 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805634 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a10737418370 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418370 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a42949673090 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949673090) (by decide +kernel) (transport p5_40123 p4_0132 a8714 a42949673090 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a8589934722 a146028888194 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146028888194) (by decide +kernel) (transport p5_40123 p4_0231 a8714 a146028888194 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a8589934722 a558345748610 ((4,3),false) (by decide +kernel) (by decide +kernel) r1)

def a8589934602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false)}

def a8589935114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,0),false)}

def a8589936650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,0),false)}

def a8589942794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,0),false)}

def a8589967370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,0),false)}

def a8590065674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,0),false)}

def a8590458890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,0),false)}

def a8592031754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,0),false)}

def a8598323210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,0),false)}

def a8623489034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,0),false)}

def a8623663370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8634565130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8724152330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,0),false)}

def a9126805514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,0),false)}

def a10737418250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,0),false)}

def a42949672970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,1),false)}

def a146028888074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,2),false)}

theorem r43 : RobS (insert first (PHP 5 4)) 2 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934602 a560501653610 (by decide +kernel) r17)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a560501653610 ((0,2),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a8589934602 a146567864474 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8589934602 a8589935114 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589934602 a8589936650 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8589942794 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8589967370 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8589934602 a8590065674 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589934602 a8590458890 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40213 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8592031754 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04213 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a8598323210 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8589934602 a8623489034 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r28)))
  · exact Or.inl (branch_weaken a8589934602 a8724152330 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a9126805514 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934602 a10737418250 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418250 a560501653610 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a42949672970 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949672970) (by decide +kernel) (transport p5_04123 p4_0123 a2570 a42949672970 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a8589934602 a146028888074 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146028888074) (by decide +kernel) (transport p5_04123 p4_0123 a8714 a146028888074 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a8589934602 a558345748490 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r17))

def a131594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false)}

def a524810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,1),false)}

def a671088648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false)}

def a671088650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,2),false)}

def a671088776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,2),false)}

def a671089160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false),((3,2),false)}

def a671090696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false),((3,2),false)}

def a671096840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,2),false)}

def a671121416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,2),false)}

def a671219720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,2),false)}

def a671612936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false),((3,2),false)}

def a673185800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a679477256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261023240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,0),false)}

def a35030827016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35031393800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041708040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a138110042120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112147610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a550426902536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,3),false)}

theorem r44 : RobS (insert first (PHP 5 4)) 2 (↑a671088648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a671088648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088648 a671088650 (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088648 a671088650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671088648 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a671088680 ((0,2),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a671088648 a671088776 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088776 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671089160 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671089160 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671090696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090696 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671096840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671096840 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671121416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121416 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671219720 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219720 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a671612936 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612936 a35031393800 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031393800) (by decide +kernel) (transport p5_13024 p4_2031 a551911719530 a35031393800 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a673185800 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185800 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03214 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a679477256 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477256 a35041708040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35041708040) (by decide +kernel) (transport p5_23014 p4_2031 a551911719530 a35041708040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a671088648 a551542620296 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a671088648 a671088648 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a671088648 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a11425415690 ((3,3),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a671088648 a9261023240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023240 a11425415690 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a671088648 a35030827016 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35030827016) (by decide +kernel) (transport p5_30412 p4_1203 a131594 a35030827016 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a671088648 a138110042120 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138110042120) (by decide +kernel) (transport p5_30412 p4_1203 a524810 a138110042120 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a671088648 a550426902536 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902536 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2097674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,2),false)}

def a2281701384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false)}

def a2281701386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,3),false)}

def a2281701416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,3),false)}

def a2281701896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false),((3,3),false)}

def a2281703432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false),((3,3),false)}

def a2281709576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,3),false)}

def a2281734152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,3),false)}

def a2281832456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,3),false)}

def a2282225672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false),((3,3),false)}

def a2283798536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a2290089992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a10871635976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,0),false)}

def a36641439752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36642006536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36652320776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139720654856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a140024750120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r45 : RobS (insert first (PHP 5 4)) 2 (↑a2281701384 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2281701384 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701384 a2281701386 (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r21))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701384 a2281701386 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a2281701416 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701416 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a2281701384 a2281701512 ((0,3),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2281701384 a2281701896 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701896 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281703432 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703432 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281709576 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2281734152 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734152 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a2281701384 a2281832456 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832456 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2282225672 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225672 a36642006536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36642006536) (by decide +kernel) (transport p5_13024 p4_3021 a551911719530 a36642006536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2283798536 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798536 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701384 a2290089992 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089992 a552045936746 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a2281701384 a140024750120 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a11425415690 ((3,2),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a2281701384 a2281701384 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701384 a10871635976 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635976 a11425415690 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a2281701384 a36641439752 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36641439752) (by decide +kernel) (transport p5_30412 p4_1302 a131594 a36641439752 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2281701384 a139720654856 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a139720654856) (by decide +kernel) (transport p5_30412 p4_1320 a2097674 a139720654856 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2281701384 a552037515272 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515272 a552045936746 (by decide +kernel) r21))

def a167772168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false)}

def a167772200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((3,1),false)}

def a167772296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((3,1),false)}

def a167772680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,1),false)}

def a167903240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a168296456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a169869320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a34527510536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528077320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538391560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606725640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923586056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r46 : RobS (insert first (PHP 5 4)) 2 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772168 a167772170 (by decide +kernel) r4)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772168 a167772170 ((0,0),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a167772168 a167772296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a167772168 a167772680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772680 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167774216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774216 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167780360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167804936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167903240 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903240 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a168296456 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296456 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a169869320 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869320 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a176160776 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160776 a34538391560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34538391560) (by decide +kernel) (transport p5_23014 p4_0231 a551911719530 a34538391560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a551542620296 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a140024750120 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a8757706760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a167772168 a34527510536 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34527510536) (by decide +kernel) (transport p5_30412 p4_1023 a131594 a34527510536 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a167772168 a137606725640 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137606725640) (by decide +kernel) (transport p5_30412 p4_1023 a2097674 a137606725640 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a167772168 a549923586056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586056 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8396810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false)}

def a8724152448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false)}

def a8724152456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,0),false)}

def a8724152480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((4,0),false)}

def a8724152960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false),((4,0),false)}

def a8724154496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false),((4,0),false)}

def a8724160640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false),((4,0),false)}

def a8724185216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724283520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,0),false)}

def a8724676736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((4,0),false)}

def a8726249600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8732541056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,1),false),((4,0),false)}

def a9261023360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a10871636096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a43083890816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a146163105920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,2),false)}

theorem r47 : RobS (insert first (PHP 5 4)) 2 (↑a8724152448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8724152448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8724152448 a8724152450 (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8724152448 a8724152450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724152456 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152456 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8724152448 a8724152480 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152480 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a8724152960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152960 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8724152448 a8724154496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724154496 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724160640 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a9126838280 a8724160640 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a8724152448 a8724185216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185216 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724283520 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283520 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8724152448 a8724676736 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676736 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04213 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8726249600 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a9126838280 a8726249600 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a8724152448 a8732541056 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732541056 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34021 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8757706880 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706880 a8757838505 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a9261023360 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023360 a11425415810 (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8724152448 a10871636096 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636096 a11425415810 (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a43083890816 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43083890816) (by decide +kernel) (transport p5_43012 p4_1032 a2097674 a43083890816 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8724152448 a146163105920 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146163105920) (by decide +kernel) (transport p5_43012 p4_0213 a8396810 a146163105920 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a8724152448 a558479966336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966336 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r47

end RUPResearch.KernelDominance2
