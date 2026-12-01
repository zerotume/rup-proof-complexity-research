import KernelDominance6Node17

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a547356672 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false)}

def a547356674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,2),false)}

def a547356680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,2),false)}

def a547356704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,2),false)}

def a547356800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,2),false)}

def a547357184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((3,2),false)}

def a547358720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((3,2),false)}

def a547364864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((3,2),false)}

def a547389440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((3,2),false)}

theorem r288 : RobS (insert first (PHP 5 4)) 2 (↑a547356672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a547356672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a547356672 a547356674 (by decide +kernel) (cube_mono a547356674 a137986318490 (by decide +kernel) r158))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a547356672 a547356674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356674 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a547356672 a547356680 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356680 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a547356672 a547356704 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356704 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a547356672 a547356800 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356800 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a547356672 a547357184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a547357184 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a547356672 a547358720 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a547358720 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a547356672 a547364864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547364864 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a547356672 a547389440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a547389440 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a547356672 a35041708040 ((2,0),false) (by decide +kernel) (by decide +kernel) r104)
  · exact Or.inl (branch_weaken a547356672 a9171436034 ((2,1),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a547356672 a547356672 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a547356672 a547356672 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a547356672 a580911104 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a580911104 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a547356672 a681574400 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a681574400 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a547356672 a547356672 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a547356672 a2694840320 ((3,3),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a547356672 a9137291264 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9137291264 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a547356672 a34907095040 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34907095040 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a547356672 a137986310144 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137986310144 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a547356672 a550303170560 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550303170560 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2156396544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false)}

def a2156396546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156396672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156397056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156398592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156404736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((3,3),false)}

def a2156429312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((3,3),false)}

theorem r289 : RobS (insert first (PHP 5 4)) 2 (↑a2156396544 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2156396544 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2156396544 a2156396546 (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2156396544 a2156396546 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2156396544 a2156396552 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396552 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2156396544 a2156396576 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396576 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2156396544 a2156396672 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396672 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a2156396544 a2156397056 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156397056 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a2156396544 a2156398592 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156398592 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a2156396544 a2156404736 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156404736 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a2156396544 a2156429312 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156429312 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2156396544 a140133408800 ((2,0),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a10782048770 ((2,2),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a2189950976 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189950976 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2156396544 a2290614272 ((3,1),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a2156396544 a2693267456 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2693267456 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2156396544 a2156396544 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156396544 a10746331136 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10746331136 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2156396544 a36516134912 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36516134912 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2156396544 a139595350016 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139595350016 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2156396544 a551912210432 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551912210432 a551912243306 (by decide +kernel) r160))

def a539492352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false)}

def a539492354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,2),false)}

def a539492360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,2),false)}

def a539492384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,2),false)}

def a539492480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,2),false)}

def a539492864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((3,2),false)}

def a539494400 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((3,2),false)}

def a539500544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((3,2),false)}

def a539525120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((3,2),false)}

theorem r290 : RobS (insert first (PHP 5 4)) 2 (↑a539492352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a539492352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a539492352 a539492354 (by decide +kernel) (cube_mono a539492354 a137978454170 (by decide +kernel) r161))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a539492352 a539492354 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492354 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a539492352 a539492360 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492360 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a539492352 a539492384 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492384 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a539492352 a539492480 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492480 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a539492352 a539492864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492864 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a539492352 a539494400 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a539494400 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a539492352 a539500544 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539500544 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a539492352 a539525120 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539525120 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a539492352 a552447148160 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a539492352 a539492352 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539492352 a539492352 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539492352 a9171436034 ((2,3),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a539492352 a573046784 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a573046784 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a539492352 a673710080 ((3,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a539492352 a539492352 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539492352 a2686976000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686976000 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a539492352 a9129426944 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9129426944 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a539492352 a34899230720 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34899230720 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a539492352 a137978445824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137978445824 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a539492352 a550295306240 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550295306240 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2156003328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false)}

def a2156003330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156003840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156005376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156011520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((3,3),false)}

def a2156036096 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((3,3),false)}

theorem r291 : RobS (insert first (PHP 5 4)) 2 (↑a2156003328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2156003328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2156003328 a2156003330 (by decide +kernel) (cube_mono a2156003330 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2156003328 a2156003330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003330 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2156003328 a2156003336 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003336 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2156003328 a2156003360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003360 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2156003328 a2156003456 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003456 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a2156003328 a2156003840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003840 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a2156003328 a2156005376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156005376 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a2156003328 a2156011520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156011520 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a2156003328 a2156036096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156036096 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a140133408800 ((2,1),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a2156003328 a36652320776 ((2,2),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a2189557760 ((3,0),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a2156003328 a2290221056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290221056 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2156003328 a2692874240 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692874240 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2156003328 a2156003328 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2156003328 a10745937920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745937920 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2156003328 a36515741696 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515741696 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2156003328 a139594956800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594956800 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2156003328 a551911817216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911817216 a551911850090 (by decide +kernel) r163))

def a539099136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false)}

def a539099138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,2),false)}

def a539099144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,2),false)}

def a539099168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,2),false)}

def a539099264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,2),false)}

def a539099648 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((3,2),false)}

def a539101184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((3,2),false)}

def a539107328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((3,2),false)}

def a539131904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((3,2),false)}

theorem r292 : RobS (insert first (PHP 5 4)) 2 (↑a539099136 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a539099136 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a539099136 a539099138 (by decide +kernel) (cube_mono a539099138 a137978060954 (by decide +kernel) r164))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a539099136 a539099138 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099138 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a539099136 a539099144 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099144 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a539099136 a539099168 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099168 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a539099136 a539099264 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099264 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a539099136 a539099648 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099648 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a539099136 a539101184 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a539101184 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a539099136 a539107328 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539107328 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a539099136 a539131904 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a539131904 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a539099136 a539099136 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539099136 a552447148160 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a539099136 a539099136 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539099136 a35041708040 ((2,3),false) (by decide +kernel) (by decide +kernel) r104)
  · exact Or.inl (branch_weaken a539099136 a572653568 ((3,0),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a539099136 a673316864 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a673316864 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a539099136 a539099136 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a539099136 a2686582784 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686582784 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a539099136 a9129033728 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9129033728 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a539099136 a34898837504 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898837504 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a539099136 a137978052608 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137978052608 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a539099136 a550294913024 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294913024 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a143130624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false)}

def a143130626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,1),false)}

def a143130752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,1),false)}

def a143131136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((3,1),false)}

def a143132672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((3,1),false)}

def a143138816 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((3,1),false)}

def a143163392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((3,1),false)}

theorem r293 : RobS (insert first (PHP 5 4)) 2 (↑a143130624 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a143130624 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a143130624 a143130626 (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) r185))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a143130624 a143130626 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a143130624 a143130632 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130632 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a143130624 a143130656 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130656 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a143130624 a143130752 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130752 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a143130624 a143131136 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a143131136 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a143130624 a143132672 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143132672 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a143130624 a143138816 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a143138816 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a143130624 a143163392 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a143163392 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a143130624 a138120142880 ((2,0),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a143130624 a143130624 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a8768782850 ((2,2),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a143130624 a143130624 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a176685056 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176685056 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a143130624 a143130624 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a143130624 a680001536 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a680001536 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a143130624 a2290614272 ((3,3),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a143130624 a8733065216 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8733065216 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a143130624 a34502868992 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502868992 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a143130624 a137582084096 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137582084096 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a143130624 a549898944512 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898944512 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a42074112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false)}

def a42074114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,0),false)}

def a42074624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((3,0),false)}

def a42076160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((3,0),false)}

def a42082304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((3,0),false)}

def a42106880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((3,0),false)}

theorem r294 : RobS (insert first (PHP 5 4)) 2 (↑a42074112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42074112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42074112 a42074114 (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42074112 a42074114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a42074112 a42074120 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074120 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a42074112 a42074144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074144 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a42074112 a42074240 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074240 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a42074112 a42074624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074624 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a42074112 a42076160 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42076160 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a42074112 a42082304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42082304 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a42074112 a42106880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42106880 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a42074112 a42074112 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a138019479584 ((2,1),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a42074112 a34538391560 ((2,2),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a42074112 a42074112 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a42074112 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42074112 a176291840 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176291840 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a42074112 a578945024 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a578945024 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a42074112 a2189557760 ((3,3),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a42074112 a8632008704 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8632008704 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a42074112 a34401812480 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401812480 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a42074112 a137481027584 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137481027584 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a42074112 a549797888000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797888000 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a136839168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false)}

def a136839170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((3,1),false)}

def a136841216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((3,1),false)}

def a136847360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a136871936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((3,1),false)}

theorem r295 : RobS (insert first (PHP 5 4)) 2 (↑a136839168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a136839168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136839168 a136839170 (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) r187))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136839168 a136839170 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136839168 a136839176 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839176 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a136839168 a136839200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839200 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136839168 a136839296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839296 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136839168 a136839680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839680 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a136839168 a136841216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136841216 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136839168 a136847360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136847360 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a136839168 a136871936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136871936 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a136839168 a552044494976 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a136839168 a136839168 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a136839168 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a8768782850 ((2,3),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a136839168 a170393600 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a170393600 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a136839168 a136839168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a673710080 ((3,2),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a136839168 a2284322816 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2284322816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a8726773760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726773760 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a136839168 a34496577536 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496577536 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136839168 a137575792640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575792640 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a549892653056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892653056 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134873088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false)}

def a134873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,1),false)}

def a134875136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a134881280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,1),false)}

def a134905856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,1),false)}

theorem r296 : RobS (insert first (PHP 5 4)) 2 (↑a134873088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134873088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134873088 a134873090 (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) r188))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134873088 a134873090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134873088 a134873096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873096 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a134873088 a134873120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873120 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134873088 a134873216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873216 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134873088 a134873600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873600 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a134873088 a134875136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134875136 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134873088 a134881280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134881280 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a134873088 a134905856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134905856 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a134873088 a134873088 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a134873088 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a552044494976 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134873088 a138120142880 ((2,3),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a134873088 a168427520 ((3,0),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a134873088 a134873088 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a671744000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671744000 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a134873088 a2282356736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282356736 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a8724807680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724807680 a713099446280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a34494611456 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494611456 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134873088 a137573826560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573826560 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a134873088 a549890686976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890686976 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a35782656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false)}

def a35782658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,0),false)}

def a35782664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,0),false)}

def a35782688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,0),false)}

def a35782784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,0),false)}

def a35783168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((3,0),false)}

def a35784704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((3,0),false)}

def a35790848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((3,0),false)}

def a35815424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((3,0),false)}

theorem r297 : RobS (insert first (PHP 5 4)) 2 (↑a35782656 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35782656 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35782656 a35782658 (by decide +kernel) (cube_mono a35782658 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35782656 a35782658 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782658 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a35782656 a35782664 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782664 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35782656 a35782688 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782688 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35782656 a35782784 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782784 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35782656 a35783168 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35783168 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35782656 a35784704 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35784704 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a35782656 a35790848 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35790848 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a35782656 a35815424 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35815424 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a35782656 a35782656 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35782656 a551943831680 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a35782656 a35782656 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35782656 a34538391560 ((2,3),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a35782656 a35782656 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35782656 a170000384 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a170000384 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a35782656 a572653568 ((3,2),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a35782656 a2183266304 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183266304 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35782656 a8625717248 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625717248 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35782656 a34395521024 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395521024 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a35782656 a137474736128 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474736128 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35782656 a549791596544 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791596544 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34209792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false)}

def a34209794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false)}

def a34210304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,0),false)}

def a34211840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a34217984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,0),false)}

def a34242560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,0),false)}

theorem r298 : RobS (insert first (PHP 5 4)) 2 (↑a34209792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34209792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34209792 a34209794 (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34209792 a34209794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a34209792 a34209800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209800 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34209792 a34209824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209824 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34209792 a34209920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209920 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34209792 a34210304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34210304 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34209792 a34211840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34211840 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a34209792 a34217984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34217984 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a34209792 a34242560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34242560 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a34209792 a34209792 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a34209792 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a551943831680 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34209792 a138019479584 ((2,3),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a34209792 a34209792 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a168427520 ((3,1),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a34209792 a571080704 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a571080704 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a34209792 a2181693440 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181693440 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34209792 a8624144384 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624144384 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34209792 a34393948160 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393948160 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a34209792 a137473163264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473163264 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a34209792 a549790023680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549790023680 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a713099315336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r299 : RobS (insert first (PHP 5 4)) 2 (↑a687194767488 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687194767488 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687194767488 a687194767490 (by decide +kernel) (cube_mono a687194767490 a687733743770 (by decide +kernel) r129))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687194767488 a687194767490 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767490 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687194767488 a687194767496 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767496 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687194767488 a687194767520 ((0,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a687194767488 a687194767488 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767488 a687194768000 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194768000 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687194767488 a687194769536 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769536 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687194767488 a687194775680 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194775680 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687194767488 a687194800256 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194800256 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767488 a687194898560 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898560 a725883159170 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a687194767488 a687195291776 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291776 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767488 a687196864640 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864640 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687194767488 a687203156096 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156096 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687194767488 a687228321920 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321920 a725883159170 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a687194767488 a687328985216 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985216 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767488 a687731638400 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638400 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a687194767488 a689342251136 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251136 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a687194767488 a713099315336 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687194767488 a725883159170 ((4,1),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a687194767488 a687194767488 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767488 a687194767488 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a584115552384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false),((4,3),false)}

def a584115552386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false),((4,3),false)}

def a584115552416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,1),false),((4,3),false)}

def a584115552896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((4,1),false),((4,3),false)}

def a584115554432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((4,1),false),((4,3),false)}

def a584115560576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((4,1),false),((4,3),false)}

def a584115585152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,1),false),((4,3),false)}

def a584115683456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,1),false),((4,3),false)}

def a584117649536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,1),false),((4,3),false)}

def a584149106816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false),((4,3),false)}

def a584652423296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,1),false),((4,3),false)}

def a661963940000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r300 : RobS (insert first (PHP 5 4)) 2 (↑a584115552384 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a584115552384 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584115552384 a584115552386 (by decide +kernel) (cube_mono a584115552386 a584250296486 (by decide +kernel) r136))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584115552384 a584115552386 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552386 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584115552384 a584115552392 ((0,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a584115552384 a584115552416 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552416 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584115552384 a584115552384 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584115552384 a584115552896 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552896 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584115552384 a584115554432 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115554432 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584115552384 a584115560576 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115560576 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584115552384 a584115585152 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115585152 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584115552384 a584115683456 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683456 a725883159170 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a584115552384 a584116076672 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116076672 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584115552384 a584117649536 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649536 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584115552384 a584123940992 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123940992 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584115552384 a584149106816 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106816 a725883159170 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a584115552384 a584249770112 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249770112 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584115552384 a584652423296 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423296 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584115552384 a586263036032 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263036032 a586271451776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586271457386 a586271451776 (by decide +kernel) (by decide +kernel) r114)))
  · exact Or.inl (branch_weaken a584115552384 a661963940000 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a584115552384 a584115552384 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584115552384 a725883159170 ((4,2),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a584115552384 a584115552384 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r301 : RobS (insert first (PHP 5 4)) 2 (↑a558345748608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345748608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748608 a558345748610 (by decide +kernel) r20)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748608 a558345748610 ((0,0),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a558345748608 a558345748616 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748616 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345748608 a558345748640 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748640 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748608 a558345749120 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345749120 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558345748608 a558345750656 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750656 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558345748608 a558345756800 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756800 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558345748608 a558345781376 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781376 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558345879680 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879680 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345748608 a558346272896 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272896 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558347845760 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845760 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558354137216 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137216 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558345748608 a558379303040 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303040 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345748608 a558479966336 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966336 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a558882619520 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619520 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748608 a560493232256 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232256 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748608 a661963940000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748608 a713099315336 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748608 a558345748608 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a34896609408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,1),false)}

def a34896609410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,1),false)}

def a34896609416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((4,1),false)}

def a34896609440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((4,1),false)}

def a34896609920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,2),false),((4,1),false)}

def a34896611456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,2),false),((4,1),false)}

def a34896617600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,2),false),((4,1),false)}

def a34896642176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,2),false),((4,1),false)}

def a34897133696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,1),false)}

def a34898706560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,2),false),((4,1),false)}

def a34930163840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false),((4,1),false)}

def a37044093056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a43486544000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false),((4,1),false)}

theorem r302 : RobS (insert first (PHP 5 4)) 2 (↑a34896609408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34896609408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34896609408 a34896609410 (by decide +kernel) (cube_mono a34896609410 a172337668250 (by decide +kernel) r130))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34896609408 a34896609410 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609410 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609408 a34896609416 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609416 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609408 a34896609440 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609440 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a34896609408 a34896609408 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896609408 a34896609920 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34896642050 a34896609920 (by decide +kernel) (by decide +kernel) r63))
  · exact Or.inl (branch_weaken a34896609408 a34896611456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896611456 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a34896609408 a34896617600 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896617600 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609408 a34896642176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896642176 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34896609408 a34896740480 ((2,0),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a34896609408 a34897133696 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897133696 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a34896609408 a34898706560 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898706560 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609408 a34904998016 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34904998016 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34896609408 a34930163840 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163840 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a34896609408 a35030827136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827136 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a34896609408 a34896609408 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896609408 a37044093056 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044093056 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a34896609408 a43486544000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486544000 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34896609408 a34896609408 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896609408 a172335562880 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335562880 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609408 a584652423296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423296 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a11274289280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r303 : RobS (insert first (PHP 5 4)) 2 (↑a9126805632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9126805632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9126805632 a9126805634 (by decide +kernel) (cube_mono a9126805634 a146567864474 (by decide +kernel) r131))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9126805632 a9126805634 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805634 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805632 a9126805640 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805640 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805632 a9126805664 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805664 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9126805632 a9126805632 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805632 a9126806144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126806144 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9126805632 a9126807680 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9126838280 a9126807680 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a9126805632 a9126813824 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813824 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805632 a9126838400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126838400 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805632 a9126936704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936704 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9126805632 a9127329920 ((2,1),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a9126805632 a9128902784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902784 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805632 a9135194240 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194240 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805632 a9160360064 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160360064 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9126805632 a9261023360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023360 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a9126805632 a9126805632 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805632 a11274289280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289280 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a9126805632 a9126805632 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805632 a43486544000 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486544000 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805632 a146565759104 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759104 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805632 a558882619520 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619520 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r303

end RUPResearch.KernelDominance6
