import KernelDominance7Node19

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2097186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false)}

def a2097698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,2),false)}

def a2099234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false)}

def a2105378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false)}

def a2129954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,2),false)}

def a34361835554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,1),false)}

def a549757911074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,3),false)}

theorem r320 : RobS (insert first (PHP 5 4)) 2 (↑a2097186 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2097186 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097186 a551913816170 (by decide +kernel) r121)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097186 a2097186 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097186 a551913816170 ((0,1),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a2097186 a2097186 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097186 a34496579750 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2097186 a2097698 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097698 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2097186 a2099234 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2097186 a2105378 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105378 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097186 a2129954 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129954 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2097186 a2228258 ((2,0),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a2097186 a2621474 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621474 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097186 a2097186 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097186 a10485794 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485794 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2097186 a35651618 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651618 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097186 a136314914 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314914 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02134 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097186 a538968098 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968098 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2097186 a2149580834 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580834 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2097186 a8592031778 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031778 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097186 a34361835554 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361835554) (by decide +kernel) (transport p5_02413 p4_2013 a2097674 a34361835554 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2097186 a137441050658 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050658 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2097186 a549757911074 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911074 a551913816170 (by decide +kernel) r121))

def a131202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false)}

def a131714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false)}

def a133250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,0),false)}

def a139394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,0),false)}

def a163970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false)}

def a34359869570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,1),false)}

def a137439084674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,2),false)}

theorem r321 : RobS (insert first (PHP 5 4)) 2 (↑a131202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131202 a137978060954 (by decide +kernel) r128)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131202 a131202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a137978060954 ((0,1),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a131202 a34494613670 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a131202 a131202 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a131714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131714 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a131202 a133250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133250 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a139394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139394 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a131202 a163970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163970 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a131202 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a655490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655490 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a2228354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228354 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a131202 a8519810 ((2,3),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a131202 a33685634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685634 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a131202 a134348930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a537002114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002114 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a131202 a2147614850 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614850 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a8590065794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065794 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a131202 a34359869570 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359869570) (by decide +kernel) (transport p5_02413 p4_0312 a2097674 a34359869570 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a131202 a137439084674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084674 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a131202 a549755945090 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a131106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false)}

def a131618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false)}

def a133154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,0),false)}

def a139298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false)}

def a163874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,0),false)}

def a34359869474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,1),false)}

def a549755944994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,3),false)}

theorem r322 : RobS (insert first (PHP 5 4)) 2 (↑a131106 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131106 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131106 a551911850090 (by decide +kernel) r127)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131106 a131106 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131106 a551911850090 ((0,1),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a131106 a131106 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131106 a34494613670 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a131106 a131618 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131618 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a131106 a133154 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133154 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131106 a139298 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139298 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a131106 a163874 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163874 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a131106 a131106 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131106 a655394 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655394 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131106 a2228258 ((2,2),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a131106 a8519714 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519714 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a131106 a33685538 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685538 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a131106 a134348834 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348834 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02134 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131106 a537002018 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002018 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a131106 a2147614754 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614754 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a131106 a8590065698 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065698 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a131106 a34359869474 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359869474) (by decide +kernel) (transport p5_02413 p4_0213 a2097674 a34359869474 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a131106 a137439084578 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084578 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a131106 a549755944994 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944994 a551911850090 (by decide +kernel) r127))

def a8592031872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false)}

def a8592031880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,0),false)}

def a8592032384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((4,0),false)}

def a8592033920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((4,0),false)}

def a8592040064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((4,0),false)}

def a8592064640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592556160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((4,0),false)}

def a42951770240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false),((4,1),false)}

theorem r323 : RobS (insert first (PHP 5 4)) 2 (↑a8592031872 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8592031872 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592031872 a8592031874 (by decide +kernel) (cube_mono a8592031874 a146567864474 (by decide +kernel) r105))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592031872 a8592031874 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031874 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031872 a8592031880 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031880 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031872 a8592031904 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031904 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592031872 a8592031872 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031872 a8592032384 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592032384 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592031872 a8592033920 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8592064520 a8592033920 (by decide +kernel) (by decide +kernel) r98))
  · exact Or.inl (branch_weaken a8592031872 a8592040064 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592040064 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031872 a8592064640 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592064640 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031872 a8592162944 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162944 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592031872 a8592556160 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556160 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031872 a8592031872 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031872 a8600420480 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420480 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031872 a8625586304 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586304 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592031872 a8726249600 ((3,1),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a8592031872 a9128902784 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902784 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031872 a10739515520 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515520 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031872 a8592031872 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031872 a42951770240 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42951770240) (by decide +kernel) (transport p5_42013 p4_0123 a8396810 a42951770240 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a8592031872 a146030985344 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985344 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8592031872 a558347845760 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845760 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8598323232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,0),false)}

def a8598323240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((4,0),false)}

def a8598323744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((4,0),false)}

def a8598325280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((4,0),false)}

def a8598331424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598356000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((4,0),false)}

def a8598847520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((4,0),false)}

def a42958061600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,0),false),((4,1),false)}

theorem r324 : RobS (insert first (PHP 5 4)) 2 (↑a8598323232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8598323232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598323232 a8598323234 (by decide +kernel) (cube_mono a8598323234 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598323232 a8598323234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323234 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8598323232 a8598323240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323240 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8598323232 a8598323232 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323232 a8598323360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323360 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598323232 a8598323744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323744 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598323232 a8598325280 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8598331400 a8598325280 (by decide +kernel) (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8598323232 a8598331424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598331424 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a8598323232 a8598356000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598356000 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8598323232 a8598454304 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454304 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598323232 a8598847520 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847520 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a8598323232 a8600420384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420384 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a8598323232 a8598323232 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323232 a8631877664 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877664 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598323232 a8732540960 ((3,1),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a8598323232 a9135194144 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194144 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a8598323232 a10745806880 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806880 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8598323232 a8598323232 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323232 a42958061600 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42958061600) (by decide +kernel) (transport p5_40213 p4_0123 a8396810 a42958061600 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a8598323232 a146037276704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276704 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598323232 a558354137120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137120 a560501653610 (by decide +kernel) r93))

def a137439477888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,2),false)}

def a137439477890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,2),false)}

def a137439478400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((4,2),false)}

def a137439479936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((4,2),false)}

def a137439486080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((4,2),false)}

def a137439510656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439608960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a146029412480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,2),false)}

def a171799216256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,1),false),((4,2),false)}

theorem r325 : RobS (insert first (PHP 5 4)) 2 (↑a137439477888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439477888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477888 a137439477890 (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) r125))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477888 a137439477890 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477888 a137439477896 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477896 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477888 a137439477920 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477920 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a137439478400 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439510530 a137439478400 (by decide +kernel) (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a137439477888 a137439479936 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479936 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439486080 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439486080 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477888 a137439510656 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439510656 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439608960 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608960 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a137441575040 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441575040 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477888 a137447866496 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866496 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a137439477888 a137473032320 ((3,0),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a137439477888 a137573695616 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695616 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137976348800 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348800 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439477888 a139586961536 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961536 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a146029412480 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412480 a713099315336 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137439477888 a171799216256 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171799216256) (by decide +kernel) (transport p5_42013 p4_1230 a2097674 a171799216256 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a687195291776 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291776 a713099315336 (by decide +kernel) r106))

def a549756338208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,3),false)}

def a549756338210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,3),false)}

def a549756338720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((4,3),false)}

def a549756340256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((4,3),false)}

def a549756346400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756370976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,3),false)}

def a549756469280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((4,3),false)}

def a558346272800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,0),false),((4,3),false)}

def a584116076576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,1),false),((4,3),false)}

theorem r326 : RobS (insert first (PHP 5 4)) 2 (↑a549756338208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549756338208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338208 a549756338210 (by decide +kernel) (cube_mono a549756338210 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338208 a549756338210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338210 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338208 a549756338216 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338216 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338208 a549756338208 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338208 a549756338336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338336 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a549756338720 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549756346370 a549756338720 (by decide +kernel) (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a549756338208 a549756340256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340256 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a549756346400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756346400 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a549756338208 a549756370976 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370976 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338208 a549756469280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469280 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a549756338208 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338208 a549758435360 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435360 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a549764726816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726816 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338208 a549789892640 ((3,0),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a549756338208 a549890555936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555936 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a550293209120 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209120 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a549756338208 a551903821856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821856 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549756338208 a558346272800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272800 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a549756338208 a584116076576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584116076576) (by decide +kernel) (transport p5_42013 p4_1320 a2097674 a584116076576 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549756338208 a687195291680 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291680 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a549756338208 a549756338208 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439084672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,2),false)}

def a137439084680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,2),false)}

def a137439085184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((4,2),false)}

def a137439086720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((4,2),false)}

def a137439092864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((4,2),false)}

def a137439117440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((4,2),false)}

def a171798823040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,1),false),((4,2),false)}

theorem r327 : RobS (insert first (PHP 5 4)) 2 (↑a137439084672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439084672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439084672 a137439084674 (by decide +kernel) (cube_mono a137439084674 a137978060954 (by decide +kernel) r128))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439084672 a137439084674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084674 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084672 a137439084680 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084680 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084672 a137439084704 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084704 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137439084672 a137439084672 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084672 a137439085184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439085184 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137439084672 a137439086720 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439117320 a137439086720 (by decide +kernel) (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a137439084672 a137439092864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092864 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084672 a137439117440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439117440 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084672 a137439084672 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084672 a137439608960 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608960 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a137439084672 a137441181824 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181824 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084672 a137447473280 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473280 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a137439084672 a137472639104 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472639104 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137439084672 a137573302400 ((3,1),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a137439084672 a137975955584 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955584 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084672 a139586568320 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568320 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084672 a146029019264 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019264 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137439084672 a171798823040 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798823040) (by decide +kernel) (transport p5_42013 p4_1203 a8396810 a171798823040 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137439084672 a137439084672 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084672 a687194898560 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898560 a725883159170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159170) (by decide +kernel) (transport p5_40123 p4_3120 a551911719530 a725883159170 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549755944992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,3),false)}

def a549755945000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,3),false)}

def a549755945504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((4,3),false)}

def a549755947040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((4,3),false)}

def a549755953184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755977760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,3),false)}

def a584115683360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,1),false),((4,3),false)}

theorem r328 : RobS (insert first (PHP 5 4)) 2 (↑a549755944992 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755944992 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755944992 a549755944994 (by decide +kernel) (cube_mono a549755944994 a551911850090 (by decide +kernel) r127))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755944992 a549755944994 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944994 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944992 a549755945000 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945000 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944992 a549755944992 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944992 a549755945120 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945120 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755944992 a549755945504 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945504 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755944992 a549755947040 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755953160 a549755947040 (by decide +kernel) (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a549755944992 a549755953184 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755953184 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a549755944992 a549755977760 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977760 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944992 a549755944992 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944992 a549756469280 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469280 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944992 a549758042144 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042144 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944992 a549764333600 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333600 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944992 a549789499424 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499424 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755944992 a549890162720 ((3,1),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a549755944992 a550292815904 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292815904 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a549755944992 a551903428640 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428640 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944992 a558345879584 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879584 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755944992 a584115683360 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115683360) (by decide +kernel) (transport p5_42013 p4_1302 a8396810 a584115683360 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549755944992 a687194898464 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898464 a725883159074 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159074) (by decide +kernel) (transport p5_40123 p4_2130 a551911719530 a725883159074 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944992 a549755944992 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8590459008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false)}

def a8590459040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((4,0),false)}

def a8590459520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((4,0),false)}

def a8590461056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((4,0),false)}

def a8590467200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((4,0),false)}

def a8590491776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((4,0),false)}

def a42950197376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,1),false)}

theorem r329 : RobS (insert first (PHP 5 4)) 2 (↑a8590459008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590459008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590459008 a8590459010 (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590459008 a8590459010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590459016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459016 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590459008 a8590459040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459040 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a8590459520 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459520 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590459008 a8590461056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590461056 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590467200 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8590491680 a8590467200 (by decide +kernel) (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a8590459008 a8590491776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491776 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590590080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590080 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a8592556160 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556160 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8590459008 a8598847616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847616 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8590459008 a8624013440 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013440 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590459008 a8724676736 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676736 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a9127329920 ((3,2),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a8590459008 a10737942656 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942656 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a42950197376 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42950197376) (by decide +kernel) (transport p5_42013 p4_1032 a2097674 a42950197376 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8590459008 a146029412480 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412480 a713099315336 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8590459008 a558346272896 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272896 a713099315336 (by decide +kernel) r106))

def a8590458912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,0),false)}

def a8590459424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((4,0),false)}

def a8590460960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((4,0),false)}

def a8590467104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((4,0),false)}

def a42950197280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,0),false),((4,1),false)}

theorem r330 : RobS (insert first (PHP 5 4)) 2 (↑a8590458912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590458912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590458912 a8590458914 (by decide +kernel) (cube_mono a8590458914 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590458912 a8590458914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458914 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590458912 a8590458920 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458920 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590458912 a8590458912 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458912 a8590459040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459040 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590458912 a8590459424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459424 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590458912 a8590460960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590460960 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590458912 a8590467104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590467104 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a8590458912 a8590491680 ((1,3),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a8590458912 a8590589984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589984 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590458912 a8590458912 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458912 a8592556064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556064 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a8590458912 a8598847520 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847520 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a8590458912 a8624013344 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013344 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590458912 a8724676640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676640 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590458912 a9127329824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329824 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a8590458912 a10737942560 ((3,3),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a8590458912 a8590458912 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458912 a42950197280 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42950197280) (by decide +kernel) (transport p5_42013 p4_1023 a2097674 a42950197280 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8590458912 a146029412384 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412384 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a8590458912 a558346272800 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272800 a713099315240 (by decide +kernel) r109))

def a549757911048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,3),false)}

def a549757911050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,3),false)}

def a549757911560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((4,3),false)}

def a549757913096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757919240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757943816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758042120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,3),false)}

def a558347845640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,3),false)}

def a584117649416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false),((4,3),false)}

theorem r331 : RobS (insert first (PHP 5 4)) 2 (↑a549757911048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549757911048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757911048 a549757911050 (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757911048 a549757911050 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911048 a549757911080 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911080 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911048 a549757911176 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911176 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549757911048 a549757911560 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549757913090 a549757911560 (by decide +kernel) (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a549757911048 a549757913096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757913096 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757919240 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919240 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549757911048 a549757943816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943816 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911048 a549758042120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042120 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549758435336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435336 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911048 a549766299656 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299656 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911048 a549791465480 ((3,0),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a549757911048 a549892128776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128776 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a550294781960 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781960 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549757911048 a551905394696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394696 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549757911048 a558347845640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845640 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a584117649416 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584117649416) (by decide +kernel) (transport p5_40213 p4_1320 a2097674 a584117649416 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549757911048 a687196864520 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864520 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137447342088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,2),false)}

def a137447342090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,2),false)}

def a137447342600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((4,2),false)}

def a137447344136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447350280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,2),false)}

def a137447374856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((4,2),false)}

def a137447473160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,2),false)}

def a146037276680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,2),false)}

def a171807080456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,1),false),((4,2),false)}

theorem r332 : RobS (insert first (PHP 5 4)) 2 (↑a137447342088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137447342088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447342088 a137447342090 (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447342088 a137447342090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a137447342120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342120 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137447342088 a137447342216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342216 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137447342088 a137447342600 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137447344130 a137447342600 (by decide +kernel) (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a137447342088 a137447344136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447344136 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a137447350280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350280 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137447342088 a137447374856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374856 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137447342088 a137447473160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473160 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a137447342088 a137447866376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866376 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a137447342088 a137449439240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439240 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a137480896520 ((3,0),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a137447342088 a137581559816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559816 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a137984213000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984213000 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137447342088 a139594825736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825736 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137447342088 a146037276680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276680 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a171807080456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171807080456) (by decide +kernel) (transport p5_40213 p4_1230 a2097674 a171807080456 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a687203155976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155976 a689350672490 (by decide +kernel) r92))

def a549755944968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,3),false)}

def a549755945480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((4,3),false)}

def a549755947016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((4,3),false)}

def a549755977736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,3),false)}

def a584115683336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false),((4,3),false)}

def a687194898440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,2),false),((4,3),false)}

theorem r333 : RobS (insert first (PHP 5 4)) 2 (↑a549755944968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755944968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755944968 a549755944970 (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r127))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755944968 a549755944970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944968 a549755945000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945000 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944968 a549755945096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945096 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755944968 a549755945480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945480 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755944968 a549755947016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947016 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549755953160 ((1,2),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a549755944968 a549755977736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977736 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944968 a549756469256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469256 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549758042120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042120 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549764333576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333576 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944968 a549789499400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499400 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755944968 a549890162696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162696 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a550292815880 ((3,2),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a549755944968 a551903428616 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428616 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549755944968 a558345879560 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879560 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755944968 a584115683336 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115683336) (by decide +kernel) (transport p5_40213 p4_1302 a2097674 a584115683336 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755944968 a687194898440 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898440 a725883159050 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159050) (by decide +kernel) (transport p5_40123 p4_1230 a551911719530 a725883159050 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439084552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,2),false)}

def a137439085064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((4,2),false)}

def a137439086600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((4,2),false)}

def a137439092744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,2),false)}

def a171798822920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false),((4,2),false)}

theorem r334 : RobS (insert first (PHP 5 4)) 2 (↑a137439084552 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439084552 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439084552 a137439084554 (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) r128))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439084552 a137439084554 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a137439084584 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084584 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137439084552 a137439084680 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084680 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084552 a137439085064 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439085064 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137439084552 a137439086600 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439086600 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137439092744 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092744 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084552 a137439117320 ((1,3),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a137439608840 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608840 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a137439084552 a137441181704 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181704 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084552 a137447473160 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473160 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a137439084552 a137472638984 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638984 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137439084552 a137573302280 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302280 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137975955464 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955464 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137439084552 a139586568200 ((3,3),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a137439084552 a146029019144 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019144 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137439084552 a171798822920 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798822920) (by decide +kernel) (transport p5_40213 p4_1203 a2097674 a171798822920 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a687194898440 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898440 a725883159050 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159050) (by decide +kernel) (transport p5_40123 p4_1230 a551911719530 a725883159050 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8598323208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false)}

def a8598323720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((4,0),false)}

def a8598325256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((4,0),false)}

def a8598355976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((4,0),false)}

def a8600420360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,0),false)}

def a42958061576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,1),false)}

theorem r335 : RobS (insert first (PHP 5 4)) 2 (↑a8598323208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8598323208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598323208 a8598323210 (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598323208 a8598323210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a8598323240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323240 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8598323208 a8598323336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323336 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598323208 a8598323720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323720 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598323208 a8598325256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598325256 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598323208 a8598331400 ((1,2),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a8598323208 a8598355976 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355976 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8598323208 a8598454280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454280 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598323208 a8598847496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847496 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a8598323208 a8600420360 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420360 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a8631877640 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877640 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598323208 a8732540936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540936 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598323208 a9135194120 ((3,2),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a8598323208 a10745806856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806856 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a42958061576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42958061576) (by decide +kernel) (transport p5_40213 p4_1032 a2097674 a42958061576 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8598323208 a146037276680 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276680 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598323208 a558354137096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137096 a560501653610 (by decide +kernel) r93))

#print axioms r335

end RUPResearch.KernelDominance7
