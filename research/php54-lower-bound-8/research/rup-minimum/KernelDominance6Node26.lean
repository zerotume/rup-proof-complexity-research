import KernelDominance6Node25

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a549755944968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,3),false)}

def a549755944970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,3),false)}

def a549755945480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((4,3),false)}

def a549755947016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((4,3),false)}

def a549755977736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,3),false)}

def a551903428616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,3),false)}

def a687194898440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,2),false),((4,3),false)}

theorem r416 : RobS (insert first (PHP 5 4)) 2 (↑a549755944968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755944968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755944968 a549755944970 (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755944968 a549755944970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944968 a549755945000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945000 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944968 a549755945096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945096 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755944968 a549755945480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945480 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755944968 a549755947016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947016 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549755944968 a549755953160 ((1,2),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a549755944968 a549755977736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977736 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944968 a549756469256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469256 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549758042120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042120 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549764333576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333576 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944968 a549789499400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499400 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755944968 a549890162696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162696 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549755944968 a550292815880 ((3,2),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a549755944968 a551903428616 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428616 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944968 a558345879560 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879560 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755944968 a584115683336 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683336 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a549755944968 a687194898440 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898440 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439084552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,2),false)}

def a137439084554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,2),false)}

def a137439085064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((4,2),false)}

def a137439086600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((4,2),false)}

def a137439092744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,2),false)}

def a137975955464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,2),false)}

theorem r417 : RobS (insert first (PHP 5 4)) 2 (↑a137439084552 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439084552 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439084552 a137439084554 (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) r164))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439084552 a137439084554 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a137439084584 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084584 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137439084552 a137439084680 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084680 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084552 a137439085064 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439085064 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137439084552 a137439086600 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439086600 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137439084552 a137439092744 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092744 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084552 a137439117320 ((1,3),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a137439608840 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608840 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a137439084552 a137441181704 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181704 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084552 a137447473160 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473160 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a137439084552 a137472638984 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638984 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137439084552 a137573302280 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302280 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137439084552 a137975955464 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955464 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084552 a139586568200 ((3,3),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a137439084552 a146029019144 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019144 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137439084552 a171798822920 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798822920 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a687194898440 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898440 a725883159050 (by decide +kernel) r141))

def a655362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false)}

def a655394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,1),false)}

def a655490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,1),false)}

def a655874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false)}

def a657410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,1),false)}

def a663554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,1),false)}

def a688130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,1),false)}

def a537526274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,2),false)}

def a2148139010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,3),false)}

def a137439608834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,2),false)}

def a549756469250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,3),false)}

theorem r418 : RobS (insert first (PHP 5 4)) 2 (↑a655362 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a655362 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655362 a655370 (by decide +kernel) r59)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655362 a655362 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a655370 ((0,1),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a655362 a655394 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655394 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a655362 a655490 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655490 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a655362 a655874 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655874 a11425939970 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a655362 a657410 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a657410 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a655362 a663554 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663554 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a655362 a688130 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688130 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a655362 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a655362 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655362 a551910277250 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655362 a137985925154 ((2,3),false) (by decide +kernel) (by decide +kernel) r162)
  · exact Or.inl (branch_weaken a655362 a34209794 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a655362 a134873090 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a655362 a537526274 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526274 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a655362 a2148139010 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139010 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655362 a8590589954 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a655362 a34360393730 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360393730 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a655362 a137439608834 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608834 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a655362 a549756469250 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469250 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549756338178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,3),false)}

def a549756338186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,3),false)}

def a549756338690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((4,3),false)}

def a549756340226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,3),false)}

def a549756370946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,3),false)}

def a551903821826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,3),false)}

def a687195291650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r419 : RobS (insert first (PHP 5 4)) 2 (↑a549756338178 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549756338178 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338178 a549756338186 (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338178 a549756338186 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338178 a549756338210 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338210 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338178 a549756338306 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338306 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549756338178 a549756338690 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338690 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549756338178 a549756340226 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549756338178 a549756346370 ((1,2),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a549756338178 a549756370946 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370946 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338178 a549756469250 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469250 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338178 a549758435330 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435330 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549764726786 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338178 a549789892610 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549756338178 a549890555906 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555906 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549756338178 a550293209090 ((3,2),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a549756338178 a551903821826 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821826 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338178 a558346272770 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272770 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a584116076546 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116076546 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549756338178 a687195291650 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291650 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439477762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,2),false)}

def a137439477770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,2),false)}

def a137439478274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((4,2),false)}

def a137439479810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,2),false)}

def a137439485954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,2),false)}

def a137976348674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,2),false)}

theorem r420 : RobS (insert first (PHP 5 4)) 2 (↑a137439477762 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439477762 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477762 a137439477770 (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) r161))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a137439477770 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477762 a137439477794 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477794 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137439477762 a137439477890 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477762 a137439478274 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439478274 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137439477762 a137439479810 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479810 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137439477762 a137439485954 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439485954 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477762 a137439510530 ((1,3),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a137439477762 a137439608834 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608834 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a137441574914 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574914 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477762 a137447866370 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866370 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a137439477762 a137473032194 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137439477762 a137573695490 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695490 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137439477762 a137976348674 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348674 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477762 a139586961410 ((3,3),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a137439477762 a146029412354 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412354 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a171799216130 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216130 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a687195291650 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291650 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2149580808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false)}

def a2149580810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,3),false)}

def a2149580840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,3),false)}

def a2149581320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,3),false)}

def a2149582856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149589000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false)}

def a2149613576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,3),false)}

def a2149711880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false)}

def a2183135240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false)}

theorem r421 : RobS (insert first (PHP 5 4)) 2 (↑a2149580808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2149580808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149580808 a2149580810 (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149580808 a2149580810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a2149580840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580840 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2149580808 a2149580936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580936 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2149580808 a2149581320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2149582850 a2149581320 (by decide +kernel) (by decide +kernel) r178))
  · exact Or.inl (branch_weaken a2149580808 a2149582856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149582856 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2149580808 a2149589000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2149580808 a2149613576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613576 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2149580808 a2149711880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711880 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2150105096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105096 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a2157969416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969416 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2149580808 a2183135240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2283798536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798536 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2686451720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451720 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a10739515400 ((4,0),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a2149580808 a36509319176 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509319176 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2149580808 a139588534280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534280 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2149580808 a551905394696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394696 a551913816170 (by decide +kernel) r157))

def a34078752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false)}

def a34078760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,0),false)}

def a34079264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((3,0),false)}

def a34080800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((3,0),false)}

def a34086944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((3,0),false)}

theorem r422 : RobS (insert first (PHP 5 4)) 2 (↑a34078752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34078752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34078752 a34078754 (by decide +kernel) (cube_mono a34078754 a34528037030 (by decide +kernel) r150))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34078752 a34078754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078754 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078752 a34078760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078760 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34078752 a34078752 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078752 a34078880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078880 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078752 a34079264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34079264 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34078752 a34080800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34080800 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078752 a34086944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086944 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a34078752 a34111520 ((1,3),false) (by decide +kernel) (by decide +kernel) r165)
  · exact Or.inl (branch_weaken a34078752 a34209824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209824 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34078752 a34078752 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078752 a36175904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175904 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a34078752 a42467360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467360 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a34078752 a34078752 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078752 a168296480 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296480 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078752 a570949664 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949664 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a34078752 a2181562400 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562400 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a34078752 a8624013344 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013344 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34078752 a34393817120 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817120 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078752 a137473032224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032224 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a34078752 a549789892640 ((4,3),false) (by decide +kernel) (by decide +kernel) r46)

def a35651592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false)}

def a35651624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,0),false)}

def a35652104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,0),false)}

def a35653640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,0),false)}

def a35659784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false)}

theorem r423 : RobS (insert first (PHP 5 4)) 2 (↑a35651592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35651592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35651592 a35651594 (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) r149))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35651592 a35651594 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a35651624 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651624 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35651592 a35651720 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651720 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651592 a35652104 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35652104 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35651592 a35653640 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653640 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a35651592 a35659784 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651592 a35684360 ((1,3),false) (by decide +kernel) (by decide +kernel) r166)
  · exact Or.inl (branch_weaken a35651592 a35782664 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782664 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35651592 a36175880 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175880 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a44040200 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040200 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a35651592 a35651592 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651592 a169869320 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869320 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a572522504 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522504 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651592 a2183135240 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651592 a8625586184 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586184 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35651592 a34395389960 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395389960 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a35651592 a137474605064 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605064 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651592 a549791465480 ((4,3),false) (by decide +kernel) (by decide +kernel) r47)

def a134348832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false)}

def a134348834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,1),false)}

def a134349344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((3,1),false)}

def a134350880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((3,1),false)}

def a134357024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((3,1),false)}

theorem r424 : RobS (insert first (PHP 5 4)) 2 (↑a134348832 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134348832 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348832 a134348834 (by decide +kernel) (cube_mono a134348834 a34494613670 (by decide +kernel) r188))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348832 a134348834 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348834 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348832 a134348840 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348840 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134348832 a134348832 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348832 a134348960 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348960 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348832 a134349344 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349344 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134348832 a134350880 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350880 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348832 a134357024 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134357024 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a134348832 a134381600 ((1,3),false) (by decide +kernel) (by decide +kernel) r167)
  · exact Or.inl (branch_weaken a134348832 a134348832 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348832 a134873120 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873120 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348832 a136445984 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445984 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a134348832 a142737440 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737440 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a134348832 a167903264 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903264 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134348832 a134348832 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348832 a671219744 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219744 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a134348832 a2281832480 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832480 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a134348832 a8724283424 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283424 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134348832 a34494087200 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494087200 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348832 a137573302304 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302304 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a134348832 a549890162720 ((4,3),false) (by decide +kernel) (by decide +kernel) r50)

def a2147614728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false)}

def a2147614730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,3),false)}

def a2147615240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,3),false)}

def a2147616776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,3),false)}

def a2147647496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,3),false)}

def a2684485640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false)}

theorem r425 : RobS (insert first (PHP 5 4)) 2 (↑a2147614728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147614728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614728 a2147614730 (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614728 a2147614730 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a2147614760 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614760 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2147614728 a2147614856 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614856 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147614728 a2147615240 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615240 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147614728 a2147616776 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147616776 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2147614728 a2147622920 ((1,2),false) (by decide +kernel) (by decide +kernel) r170)
  · exact Or.inl (branch_weaken a2147614728 a2147647496 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647496 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a2148139016 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139016 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2149711880 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711880 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2156003336 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003336 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2147614728 a2181169160 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169160 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147614728 a2281832456 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832456 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a2147614728 a2684485640 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485640 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a10737549320 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549320 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147614728 a36507353096 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507353096 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a2147614728 a139586568200 ((4,2),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a2147614728 a551903428616 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428616 a551911850090 (by decide +kernel) r163))

def a537001992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false)}

def a537001994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,2),false)}

def a537002504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,2),false)}

def a537004040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,2),false)}

def a537010184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,2),false)}

theorem r426 : RobS (insert first (PHP 5 4)) 2 (↑a537001992 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a537001992 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537001992 a537001994 (by decide +kernel) (cube_mono a537001994 a137978060954 (by decide +kernel) r164))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537001992 a537001994 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001994 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537001992 a537001992 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001992 a537002024 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002024 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a537001992 a537002120 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002120 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537001992 a537002504 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002504 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a537001992 a537004040 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537004040 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a537001992 a537010184 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537010184 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537001992 a537034760 ((1,3),false) (by decide +kernel) (by decide +kernel) r169)
  · exact Or.inl (branch_weaken a537001992 a537001992 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001992 a537526280 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526280 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a537001992 a539099144 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099144 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537001992 a545390600 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390600 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a537001992 a570556424 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556424 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a537001992 a671219720 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219720 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a537001992 a537001992 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537001992 a2684485640 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485640 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a537001992 a9126936584 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936584 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a537001992 a34896740360 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896740360 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a537001992 a137975955464 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955464 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537001992 a550292815880 ((4,3),false) (by decide +kernel) (by decide +kernel) r51)

def a2149580802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false)}

def a2149580834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,3),false)}

def a2149581314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((3,3),false)}

def a2149588994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((3,3),false)}

def a2149613570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,3),false)}

def a2150105090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,3),false)}

def a2283798530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,3),false)}

theorem r427 : RobS (insert first (PHP 5 4)) 2 (↑a2149580802 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2149580802 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149580802 a2149580810 (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149580802 a2149580802 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580802 a2149580810 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2149580802 a2149580834 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580834 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2149580802 a2149580930 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580930 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2149580802 a2149581314 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149581314 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2149580802 a2149582850 ((1,1),false) (by decide +kernel) (by decide +kernel) r178)
  · exact Or.inl (branch_weaken a2149580802 a2149588994 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149588994 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2149580802 a2149613570 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613570 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2149580802 a2149711874 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711874 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580802 a2150105090 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580802 a2149580802 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580802 a2157969410 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969410 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2149580802 a2183135234 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135234 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580802 a2283798530 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798530 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580802 a2686451714 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451714 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2149580802 a2149580802 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580802 a10739515394 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515394 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2149580802 a36509319170 ((4,1),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a2149580802 a139588534274 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534274 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2149580802 a551905394690 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394690 a551913816170 (by decide +kernel) r157))

def a2148007938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false)}

def a2148007946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,3),false)}

def a2148008450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,3),false)}

def a2148009986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,3),false)}

def a2148040706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,3),false)}

def a2684878850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false)}

theorem r428 : RobS (insert first (PHP 5 4)) 2 (↑a2148007938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2148007938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007938 a2148007946 (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a2148007946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2148007938 a2148007970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007970 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2148007938 a2148008066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008066 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2148007938 a2148008450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008450 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2148007938 a2148009986 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009986 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2148007938 a2148016130 ((1,2),false) (by decide +kernel) (by decide +kernel) r176)
  · exact Or.inl (branch_weaken a2148007938 a2148040706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040706 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2148007938 a2148139010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139010 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a2150105090 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007938 a2156396546 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396546 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2148007938 a2181562370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562370 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2148007938 a2282225666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225666 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2148007938 a2684878850 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878850 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2148007938 a2148007938 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007938 a10737942530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2148007938 a36507746306 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507746306 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2148007938 a139586961410 ((4,2),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a2148007938 a551903821826 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821826 a551912243306 (by decide +kernel) r160))

def a136314882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false)}

def a136314914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,1),false)}

def a136315394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((3,1),false)}

def a136316930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false)}

def a136323074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((3,1),false)}

theorem r429 : RobS (insert first (PHP 5 4)) 2 (↑a136314882 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a136314882 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136314882 a136314890 (by decide +kernel) (cube_mono a136314890 a138112147610 (by decide +kernel) r146))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136314882 a136314882 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314882 a136314890 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314890 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136314882 a136314914 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314914 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136314882 a136315010 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315010 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136314882 a136315394 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315394 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a136314882 a136316930 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136314882 a136323074 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136323074 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136314882 a136347650 ((1,3),false) (by decide +kernel) (by decide +kernel) r171)
  · exact Or.inl (branch_weaken a136314882 a136445954 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445954 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a136314882 a136839170 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136314882 a136314882 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314882 a144703490 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703490 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a136314882 a169869314 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869314 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a136314882 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136314882 a673185794 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185794 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136314882 a2283798530 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798530 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136314882 a8726249474 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249474 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a136314882 a34496053250 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496053250 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136314882 a137575268354 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268354 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136314882 a549892128770 ((4,3),false) (by decide +kernel) (by decide +kernel) r52)

def a537395202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false)}

def a537395210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,2),false)}

def a537395714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false)}

def a537397250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false)}

def a537403394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,2),false)}

theorem r430 : RobS (insert first (PHP 5 4)) 2 (↑a537395202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a537395202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537395202 a537395210 (by decide +kernel) (cube_mono a537395210 a137978454170 (by decide +kernel) r161))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537395202 a537395202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395202 a537395210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395210 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395202 a537395234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395234 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a537395202 a537395330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395330 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395202 a537395714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395714 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a537395202 a537397250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397250 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a537395202 a537403394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537403394 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395202 a537427970 ((1,3),false) (by decide +kernel) (by decide +kernel) r172)
  · exact Or.inl (branch_weaken a537395202 a537526274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526274 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a537395202 a537395202 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395202 a539492354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492354 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395202 a545783810 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783810 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a537395202 a570949634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949634 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a537395202 a671612930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612930 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a537395202 a537395202 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395202 a2684878850 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878850 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a537395202 a9127329794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329794 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a537395202 a34897133570 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897133570 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a537395202 a137976348674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348674 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395202 a550293209090 ((4,3),false) (by decide +kernel) (by decide +kernel) r53)

def a8388768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false)}

def a8389280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((2,3),false)}

def a8390816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((2,3),false)}

def a8396960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,3),false)}

def a8421536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,3),false)}

theorem r431 : RobS (insert first (PHP 5 4)) 2 (↑a8388768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8388768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388768 a34502871206 (by decide +kernel) r185)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388768 a34502871206 ((0,0),false) (by decide +kernel) (by decide +kernel) r185)
  · exact Or.inl (branch_weaken a8388768 a8632009385 ((0,1),false) (by decide +kernel) (by decide +kernel) r186)
  · exact Or.inl (branch_weaken a8388768 a8388768 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388768 a8388768 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388768 a8389280 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389280 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a8388768 a8390816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390816 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a8388768 a8396960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396960 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a8388768 a8421536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421536 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388768 a8519840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519840 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8388768 a8913056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913056 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8388768 a10485920 ((2,2),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a8388768 a8388768 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388768 a41943200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943200 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8388768 a142606496 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606496 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8388768 a545259680 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259680 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388768 a2155872416 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872416 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a8388768 a8598323360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323360 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8388768 a34368127136 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127136 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8388768 a137447342240 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342240 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388768 a549764202656 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202656 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))

#print axioms r431

end RUPResearch.KernelDominance6
