import KernelDominance6Node28

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a34359746562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,1),false)}

def a34359746690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,1),false)}

def a34359747074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((4,1),false)}

def a34359748610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,1),false)}

def a34359877634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((4,1),false)}

def a34360270850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,1),false)}

def a34393300994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((4,1),false)}

def a34493964290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,1),false)}

def a171798700034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,1),false),((4,2),false)}

theorem r464 : RobS (insert first (PHP 5 4)) 2 (↑a34359746562 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359746562 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359746562 a34359746570 (by decide +kernel) (cube_mono a34359746570 a172337668250 (by decide +kernel) r130))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359746562 a34359746562 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359746562 a34359746570 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746570 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359746562 a34359746594 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746594 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a34359746562 a34359746690 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746690 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359746562 a34359747074 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359747074 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359746562 a34359748610 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359748610 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a34359746562 a34359746562 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359746562 a34359779330 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359779330 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359746562 a34359877634 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359877634 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a34359746562 a34360270850 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360270850 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359746562 a34361843714 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361843714 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359746562 a34368135170 ((2,3),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a34359746562 a34393300994 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393300994 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a34359746562 a34493964290 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493964290 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a34359746562 a34896617474 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896617474 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359746562 a36507230210 ((3,3),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a34359746562 a42949681154 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949681154 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359746562 a34359746562 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359746562 a171798700034 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798700034 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34359746562 a584115560450 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115560450 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false)}

def a2696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false)}

def a10376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,2),false)}

def a133256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false)}

def a2099336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,2),false)}

def a33556616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,0),false)}

def a536873096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,2),false)}

def a8589936776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,0),false)}

def a137438955656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,2),false)}

theorem r465 : RobS (insert first (PHP 5 4)) 2 (↑a2184 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2184 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2184 a137977931930 (by decide +kernel) r195)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2184 a137977931930 ((0,0),false) (by decide +kernel) (by decide +kernel) r195)
  · exact Or.inl (branch_weaken a2184 a2184 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a8623622825 ((0,2),false) (by decide +kernel) (by decide +kernel) r202)
  · exact Or.inl (branch_weaken a2184 a2184 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a2696 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2696 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2184 a2184 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a10376 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10376 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2184 a34952 ((1,3),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a2184 a133256 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133256 a8623622825 (by decide +kernel) r202))
  · exact Or.inl (branch_weaken a2184 a526472 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526472 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a2184 a2099336 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099336 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2184 a8390792 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390792 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2184 a33556616 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556616 a8623622825 (by decide +kernel) r202))
  · exact Or.inl (branch_weaken a2184 a134219912 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219912 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a2184 a536873096 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873096 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2184 a2147485832 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485832 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2184 a8589936776 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936776 a8623622825 (by decide +kernel) r202))
  · exact Or.inl (branch_weaken a2184 a34359740552 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740552 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a2184 a137438955656 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955656 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2184 a549755816072 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816072 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))

def a2088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false)}

def a2600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false)}

def a34856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,3),false)}

def a133160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false)}

def a8390696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,3),false)}

def a33556520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,0),false)}

def a2147485736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,3),false)}

def a8589936680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,0),false)}

def a549755815976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,3),false)}

theorem r466 : RobS (insert first (PHP 5 4)) 2 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2088 a551911721066 (by decide +kernel) r192)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2088 a551911721066 ((0,0),false) (by decide +kernel) (by decide +kernel) r192)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a8623622825 ((0,3),false) (by decide +kernel) (by decide +kernel) r202)
  · exact Or.inl (branch_weaken a2088 a2600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2600 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2088 a2088 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a10280 ((1,2),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a2088 a34856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34856 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2088 a133160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133160 a8623622825 (by decide +kernel) r202))
  · exact Or.inl (branch_weaken a2088 a526376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2088 a2099240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099240 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2088 a8390696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390696 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2088 a33556520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556520 a8623622825 (by decide +kernel) r202))
  · exact Or.inl (branch_weaken a2088 a134219816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a2088 a536873000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873000 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2088 a2147485736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485736 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2088 a8589936680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936680 a8623622825 (by decide +kernel) r202))
  · exact Or.inl (branch_weaken a2088 a34359740456 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740456 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a2088 a137438955560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955560 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2088 a549755815976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815976 a551911721066 (by decide +kernel) r192))

def a2058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false)}

def a10250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false)}

def a34826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,3),false)}

def a2099210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false)}

def a8390666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false)}

def a536872970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false)}

def a2147485706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,3),false)}

def a8623622410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((2,0),false),((3,0),false),((4,0),false)}

def a137438955530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,2),false)}

def a549755815946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,3),false)}

theorem r467 : RobS (insert first (PHP 5 4)) 2 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2058 a551911721066 (by decide +kernel) r192)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2058 a2058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a2058 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a551911721066 ((0,2),false) (by decide +kernel) (by decide +kernel) r192)
  · exact Or.inl (branch_weaken a2058 a137977931930 ((0,3),false) (by decide +kernel) (by decide +kernel) r195)
  · exact Or.inr (branch_weaken a2058 a8623622410 ((1,0),true) (by decide +kernel) (by decide +kernel) (cube_mono a8623622410 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a2058 a2058 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2058 a10250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10250 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2058 a34826 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34826 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2058 a133130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a2058 a526346 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2058 a2099210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2058 a8390666 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2058 a33556490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2058 a134219786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a2058 a536872970 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2058 a2147485706 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2058 a8589936650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2058 a34359740426 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740426 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a2058 a137438955530 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2058 a549755815946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r192))

def a642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false)}

def a2690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false)}

def a8834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false)}

def a524930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,1),false)}

def a2097794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,2),false)}

def a134218370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,1),false)}

def a536871554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,2),false)}

def a34359739010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,1),false)}

def a137438954114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,2),false)}

theorem r468 : RobS (insert first (PHP 5 4)) 2 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a642 a137977930394 (by decide +kernel) r196)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a642 a642 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a137977930394 ((0,1),false) (by decide +kernel) (by decide +kernel) r196)
  · exact Or.inl (branch_weaken a642 a34494483110 ((0,2),false) (by decide +kernel) (by decide +kernel) r200)
  · exact Or.inl (branch_weaken a642 a642 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a642 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a2690 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2690 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a642 a8834 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8834 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a642 a33410 ((1,3),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a642 a131714 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131714 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a642 a524930 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524930 a34494483110 (by decide +kernel) r200))
  · exact Or.inl (branch_weaken a642 a2097794 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097794 a137977930394 (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a642 a8389250 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389250 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a642 a33555074 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a642 a134218370 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218370 a34494483110 (by decide +kernel) r200))
  · exact Or.inl (branch_weaken a642 a536871554 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871554 a137977930394 (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a642 a2147484290 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484290 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a642 a8589935234 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a642 a34359739010 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359739010 a34494483110 (by decide +kernel) r200))
  · exact Or.inl (branch_weaken a642 a137438954114 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954114 a137977930394 (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a642 a549755814530 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))

def a546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false)}

def a2594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false)}

def a33314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,3),false)}

def a524834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,1),false)}

def a8389154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,3),false)}

def a134218274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,1),false)}

def a2147484194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,3),false)}

def a34359738914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,1),false)}

def a549755814434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,3),false)}

theorem r469 : RobS (insert first (PHP 5 4)) 2 (↑a546 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a546 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a546 a551911719530 (by decide +kernel) r193)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a546 a546 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a546 a551911719530 ((0,1),false) (by decide +kernel) (by decide +kernel) r193)
  · exact Or.inl (branch_weaken a546 a546 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a546 a34494483110 ((0,3),false) (by decide +kernel) (by decide +kernel) r200)
  · exact Or.inl (branch_weaken a546 a546 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a546 a2594 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2594 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a546 a8738 ((1,2),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a546 a33314 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33314 a551911719530 (by decide +kernel) r193))
  · exact Or.inl (branch_weaken a546 a131618 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131618 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a546 a524834 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524834 a34494483110 (by decide +kernel) r200))
  · exact Or.inl (branch_weaken a546 a2097698 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097698 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a546 a8389154 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389154 a551911719530 (by decide +kernel) r193))
  · exact Or.inl (branch_weaken a546 a33554978 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554978 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a546 a134218274 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218274 a34494483110 (by decide +kernel) r200))
  · exact Or.inl (branch_weaken a546 a536871458 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871458 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a546 a2147484194 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484194 a551911719530 (by decide +kernel) r193))
  · exact Or.inl (branch_weaken a546 a8589935138 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935138 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a546 a34359738914 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738914 a34494483110 (by decide +kernel) r200))
  · exact Or.inl (branch_weaken a546 a137438954018 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954018 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a546 a549755814434 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814434 a551911719530 (by decide +kernel) r193))

def a522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false)}

def a8714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false)}

def a33290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false)}

def a2097674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,2),false)}

def a8389130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,3),false)}

def a536871434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,2),false)}

def a2147484170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,3),false)}

def a34494481930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((2,1),false),((3,1),false),((4,1),false)}

def a137438953994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,2),false)}

def a549755814410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,3),false)}

theorem r470 : RobS (insert first (PHP 5 4)) 2 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a522 a551911719530 (by decide +kernel) r193)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a522 a522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a522 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) r193)
  · exact Or.inl (branch_weaken a522 a137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) r196)
  · exact Or.inl (branch_weaken a522 a522 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a522 a34494481930 ((1,1),true) (by decide +kernel) (by decide +kernel) (cube_mono a34494481930 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a522 a8714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8714 a137977930394 (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a522 a33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33290 a551911719530 (by decide +kernel) r193))
  · exact Or.inl (branch_weaken a522 a131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a522 a524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a522 a2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097674 a137977930394 (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a522 a8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389130 a551911719530 (by decide +kernel) r193))
  · exact Or.inl (branch_weaken a522 a33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a522 a134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a522 a536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871434 a137977930394 (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a522 a2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484170 a551911719530 (by decide +kernel) r193))
  · exact Or.inl (branch_weaken a522 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a522 a34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738890 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a522 a137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953994 a137977930394 (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a522 a549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814410 a551911719530 (by decide +kernel) r193))

def a549755815938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,3),false)}

def a549755815970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,3),false)}

def a549755816450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,3),false)}

def a549755848706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,3),false)}

def a549755947010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,3),false)}

def a549764204546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,3),false)}

def a549789370370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,3),false)}

def a551903299586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,3),false)}

def a584115554306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,3),false)}

def a687194769410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false),((4,3),false)}

theorem r471 : RobS (insert first (PHP 5 4)) 2 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755815938 a549755815946 (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r192))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755815946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a549755815938 a549755815970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815970 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a549755815938 a549755816066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755815938 a549755816450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816450 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755824130 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824130 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755815938 a549755848706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755848706 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a549755815938 a549755947010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947010 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755815938 a549756340226 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755815938 a549757913090 ((2,2),false) (by decide +kernel) (by decide +kernel) r177)
  · exact Or.inl (branch_weaken a549755815938 a549764204546 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755815938 a549789370370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789370370 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755815938 a549890033666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755815938 a550292686850 ((3,2),false) (by decide +kernel) (by decide +kernel) r76)
  · exact Or.inl (branch_weaken a549755815938 a551903299586 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903299586 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755815938 a558345750530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a584115554306 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115554306 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755815938 a687194769410 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769410 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438955522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false)}

def a137438955650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,2),false)}

def a137438956034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,2),false)}

def a137438963714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,2),false)}

def a137439086594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,2),false)}

def a137441052674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false)}

def a137472509954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,2),false)}

def a137975826434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false)}

def a171798693890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,2),false)}

theorem r472 : RobS (insert first (PHP 5 4)) 2 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438955522 a137438955530 (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) r195))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a137438955530 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a137438955522 a137438955554 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955554 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438955522 a137438955650 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955650 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a137438955522 a137438956034 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438956034 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a137438963714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438963714 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a137438955522 a137438988290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438988290 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438955522 a137439086594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439086594 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438955522 a137439479810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479810 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438955522 a137441052674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438955522 a137447344130 ((2,3),false) (by decide +kernel) (by decide +kernel) r173)
  · exact Or.inl (branch_weaken a137438955522 a137472509954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472509954 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438955522 a137573173250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173250 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438955522 a137975826434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975826434 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438955522 a139586439170 ((3,3),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a137438955522 a146028890114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890114 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438955522 a171798693890 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798693890 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a687194769410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769410 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2147491848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false)}

def a2147491850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,3),false)}

def a2147492360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,3),false)}

def a2147493896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,3),false)}

def a2147524616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,3),false)}

def a2148016136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,3),false)}

def a2155880456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,3),false)}

def a2181046280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false)}

def a2684362760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((3,3),false)}

def a36507230216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,1),false)}

theorem r473 : RobS (insert first (PHP 5 4)) 2 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147491848 a2147491850 (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) r191))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147491848 a2147491850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147491880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491880 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a2147491848 a2147491976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491976 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2147491848 a2147492360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492360 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2147491848 a2147493896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493896 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147524616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147524616 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a2147491848 a2147622920 ((2,0),false) (by decide +kernel) (by decide +kernel) r170)
  · exact Or.inl (branch_weaken a2147491848 a2148016136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148016136 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2147491848 a2149589000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147491848 a2155880456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880456 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a2147491848 a2181046280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2281709576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2147491848 a2684362760 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362760 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a10737426440 ((4,0),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a2147491848 a36507230216 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507230216 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2147491848 a139586445320 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445320 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147491848 a551903305736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305736 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))

def a2147491842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false)}

def a2147492354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((3,3),false)}

def a2147493890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,3),false)}

def a2147524610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,3),false)}

def a2147622914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((3,3),false)}

def a2155880450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,3),false)}

def a2281709570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((3,3),false)}

def a2684362754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,2),false),((3,3),false)}

def a10737426434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,3),false),((4,0),false)}

theorem r474 : RobS (insert first (PHP 5 4)) 2 (↑a2147491842 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147491842 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147491842 a2147491850 (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) r191))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147491842 a2147491842 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491842 a2147491850 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a2147491842 a2147491874 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491874 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a2147491842 a2147491970 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491970 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147491842 a2147492354 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492354 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147491842 a2147493890 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493890 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147491842 a2147491842 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491842 a2147524610 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147524610 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a2147491842 a2147622914 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147622914 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2147491842 a2148016130 ((2,1),false) (by decide +kernel) (by decide +kernel) r176)
  · exact Or.inl (branch_weaken a2147491842 a2149588994 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149588994 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147491842 a2155880450 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880450 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147491842 a2181046274 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046274 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491842 a2281709570 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709570 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491842 a2684362754 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362754 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147491842 a2147491842 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491842 a10737426434 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737426434 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2147491842 a36507230210 ((4,1),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a2147491842 a139586445314 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445314 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2147491842 a551903305730 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305730 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))

def a2147485698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false)}

def a2147485730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,3),false)}

def a2147486210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,3),false)}

def a2147518466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,3),false)}

def a2147616770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,3),false)}

def a2155874306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,3),false)}

def a2281703426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,3),false)}

def a2684356610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false)}

def a10737420290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,0),false)}

theorem r475 : RobS (insert first (PHP 5 4)) 2 (↑a2147485698 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147485698 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147485698 a2147485706 (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) r192))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147485698 a2147485698 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147485698 a2147485706 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485706 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2147485698 a2147485730 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485730 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2147485698 a2147485826 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485826 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147485698 a2147486210 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147486210 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147485698 a2147485698 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147485698 a2147493890 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493890 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147485698 a2147518466 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147518466 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a2147485698 a2147616770 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147616770 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2147485698 a2148009986 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148009986 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147485698 a2149582850 ((2,2),false) (by decide +kernel) (by decide +kernel) r178)
  · exact Or.inl (branch_weaken a2147485698 a2155874306 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155874306 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a2147485698 a2181040130 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040130 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2147485698 a2281703426 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703426 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147485698 a2684356610 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356610 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a2147485698 a2147485698 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147485698 a10737420290 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737420290 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a2147485698 a36507224066 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507224066 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2147485698 a139586439170 ((4,2),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a2147485698 a551903299586 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903299586 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))

def a33562632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false)}

def a33562760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false)}

def a33563144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false)}

def a33564680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false)}

def a33693704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false)}

def a34086920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false)}

def a570433544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false)}

def a34393301000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false)}

theorem r476 : RobS (insert first (PHP 5 4)) 2 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33562632 a33562634 (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) r149))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33562632 a33562634 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33562664 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562664 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a33562632 a33562760 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562760 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33562632 a33563144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33563144 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33562632 a33564680 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33564680 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33595400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33562632 a33693704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a33562632 a34086920 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086920 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33562632 a35659784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33562632 a41951240 ((2,3),false) (by decide +kernel) (by decide +kernel) r168)
  · exact Or.inl (branch_weaken a33562632 a33562632 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a167780360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33562632 a570433544 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433544 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33562632 a2181046280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a8623497224 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a33562632 a34393301000 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393301000 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a33562632 a137472516104 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516104 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33562632 a549789376520 ((4,3),false) (by decide +kernel) (by decide +kernel) r74)

def a134225922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false)}

def a134226050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,1),false)}

def a134226434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((3,1),false)}

def a134227970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,1),false)}

def a134356994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((3,1),false)}

def a134750210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,1),false)}

def a671096834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((3,2),false)}

def a8724160514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,0),false)}

theorem r477 : RobS (insert first (PHP 5 4)) 2 (↑a134225922 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134225922 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134225922 a134225930 (by decide +kernel) (cube_mono a134225930 a138112147610 (by decide +kernel) r146))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134225922 a134225922 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134225922 a134225930 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225930 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134225922 a134225954 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225954 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a134225922 a134226050 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226050 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134225922 a134226434 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226434 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134225922 a134227970 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134227970 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a134225922 a134225922 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134225922 a134258690 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134258690 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134225922 a134356994 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134356994 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a134225922 a134750210 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134750210 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134225922 a136323074 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136323074 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134225922 a142614530 ((2,3),false) (by decide +kernel) (by decide +kernel) r174)
  · exact Or.inl (branch_weaken a134225922 a167780354 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780354 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a134225922 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134225922 a671096834 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671096834 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134225922 a2281709570 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709570 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134225922 a8724160514 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724160514 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a134225922 a34493964290 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493964290 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134225922 a137573179394 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179394 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134225922 a549890039810 ((4,3),false) (by decide +kernel) (by decide +kernel) r75)

def a536872962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false)}

def a536873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,2),false)}

def a536873474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,2),false)}

def a536881154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,2),false)}

def a537004034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,2),false)}

def a538970114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false)}

def a671090690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,2),false)}

def a9126807554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,0),false)}

theorem r478 : RobS (insert first (PHP 5 4)) 2 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536872962 a536872970 (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) r195))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536872962 a536872962 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536872970 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a536872962 a536872994 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872994 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536872962 a536873090 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873090 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a536872962 a536873474 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873474 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536881154 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536881154 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a536872962 a536905730 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905730 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536872962 a537004034 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537004034 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a536872962 a537397250 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397250 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536872962 a538970114 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536872962 a545261570 ((2,3),false) (by decide +kernel) (by decide +kernel) r175)
  · exact Or.inl (branch_weaken a536872962 a570427394 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427394 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a536872962 a671090690 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090690 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a2684356610 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356610 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a536872962 a9126807554 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807554 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a536872962 a34896611330 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896611330 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536872962 a137975826434 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975826434 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536872962 a550292686850 ((4,3),false) (by decide +kernel) (by decide +kernel) r76)

def a725883159042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883161090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883167234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725883191810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r479 : RobS (insert first (PHP 5 4)) 2 (↑a725883159042 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a725883159042 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a725883159042 a725883159050 (by decide +kernel) r141)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a725883159042 a725883159042 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159042 a725883159050 ((0,1),false) (by decide +kernel) (by decide +kernel) r141)
  · exact Or.inl (branch_weaken a725883159042 a725883159074 ((0,2),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a725883159042 a725883159170 ((0,3),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a725883159042 a725883159042 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159042 a725883161090 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a725883159050 a725883161090 (by decide +kernel) (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a725883159042 a725883167234 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a725883159074 a725883167234 (by decide +kernel) (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a725883159042 a725883191810 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a725883159170 a725883191810 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a725883159042 a725883159042 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159042 a725883683330 ((2,1),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a725883159042 a725885256194 ((2,2),false) (by decide +kernel) (by decide +kernel) r93)
  · exact Or.inl (branch_weaken a725883159042 a725891547650 ((2,3),false) (by decide +kernel) (by decide +kernel) r89)
  · exact Or.inl (branch_weaken a725883159042 a725883159042 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159042 a726017376770 ((3,1),false) (by decide +kernel) (by decide +kernel) r82)
  · exact Or.inl (branch_weaken a725883159042 a726420029954 ((3,2),false) (by decide +kernel) (by decide +kernel) r79)
  · exact Or.inl (branch_weaken a725883159042 a728030642690 ((3,3),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inr (branch_weaken a725883159042 a725883159042 ((4,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159042 a725883159042 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159042 a725883159042 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725883159042 a725883159042 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r479

end RUPResearch.KernelDominance6
