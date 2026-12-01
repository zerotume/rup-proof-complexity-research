import KernelDominance8Node9

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2129928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false)}

def a2129930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false)}

def a2129960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,2),false)}

def a2130440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,2),false)}

def a2131976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,2),false)}

def a2138120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,2),false)}

def a2261000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false)}

def a10518536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((2,3),false)}

def a136347656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,1),false)}

def a539000840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,2),false)}

def a34361868296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,1),false)}

theorem r160 : RobS (insert first (PHP 5 4)) 2 (↑a2129928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2129928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2129928 a2129930 (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2129928 a2129930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a2129960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129960 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2129928 a2130056 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130056 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2130440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130440 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2131976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131976 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2138120 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2138120 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a2261000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261000 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2654216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654216 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a10518536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518536 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2129928 a35684360 ((3,0),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a2129928 a136347656 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136347656 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a539000840 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a539000840) (by decide +kernel) (transport p5_23014 p4_2130 a537395714 a539000840 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2129928 a2149613576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613576 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))
  · exact Or.inl (branch_weaken a2129928 a8592064520 ((4,0),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a2129928 a34361868296 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361868296) (by decide +kernel) (transport p5_04213 p4_1230 a537395714 a34361868296 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2129928 a137441083400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083400 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a549757943816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943816 a551913816170 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51)))

def a2099202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false)}

def a2099234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false)}

def a2099330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false)}

def a2099714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false)}

def a2107394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false)}

def a2131970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false)}

def a2230274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false)}

def a2623490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false)}

def a10487810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false)}

def a35653634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false)}

def a136316930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false)}

def a538970114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false)}

def a8592033794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false)}

def a8625760514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a34361837570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false)}

theorem r161 : RobS (insert first (PHP 5 4)) 2 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099202 a2099210 (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099202 a2099202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099330 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099714 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2107394 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623490 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653634 a8625760514 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8624145065 a8625760514 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a2099202 a136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a538970114) (by decide +kernel) (transport p5_23014 p4_2013 a537395714 a538970114 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2099202 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a2099202 a8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033794 a8625760514 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8624145065 a8625760514 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a2099202 a34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361837570) (by decide +kernel) (transport p5_14023 p4_1023 a537395714 a34361837570 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2099202 a137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977960994 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977960994) (by decide +kernel) (transport p5_10234 p4_0132 a551911719530 a137977960994 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2099202 a549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) r32)

def a163848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false)}

def a163880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false)}

def a164360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,0),false)}

def a165896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false)}

def a8552456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,3),false)}

def a134381576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,1),false)}

def a537034760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a34359902216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,1),false)}

theorem r162 : RobS (insert first (PHP 5 4)) 2 (↑a163848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a163848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a163848 a163850 (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r54))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a163848 a163850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a163848 a163848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a163880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a163880 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a163848 a163976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163976 a8623653545 (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a163848 a164360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a164360 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a165896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a165896 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r59)))
  · exact Or.inl (branch_weaken a163848 a172040 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172040 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a163848 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a163848 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a688136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a688136 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a2261000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261000 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a8552456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552456 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a163848 a33718280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718280 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r59)))
  · exact Or.inl (branch_weaken a163848 a134381576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381576 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a537034760 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537034760) (by decide +kernel) (transport p5_20314 p4_0123 a2149582850 a537034760 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a163848 a2147647496 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647496 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a163848 a8590098440 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098440 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r59)))
  · exact Or.inl (branch_weaken a163848 a34359902216 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359902216) (by decide +kernel) (transport p5_04213 p4_1032 a537395714 a34359902216 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a163848 a137439117320 ((4,2),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a163848 a549755977736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977736 a551911850090 (by decide +kernel) r54))

def a8390658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false)}

def a8390690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false)}

def a8391170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false)}

def a8398850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false)}

def a8423426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false)}

def a8914946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false)}

def a41945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false)}

def a545261570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false)}

def a8598325250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false)}

def a34368129026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false)}

theorem r163 : RobS (insert first (PHP 5 4)) 2 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8390658 a8390666 (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r56))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8390658 a8390658 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8390666 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a8390658 a8390690 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390690 a551911721066 (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a8390658 a8390786 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390786 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))
  · exact Or.inl (branch_weaken a8390658 a8391170 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8391170 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8398850 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398850 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))
  · exact Or.inl (branch_weaken a8390658 a8423426 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8423426 a551911721066 (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a8390658 a8521730 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521730 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8914946 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8914946 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a10487810 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a41945090 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41945090 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  · exact Or.inl (branch_weaken a8390658 a142608386 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608386 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a545261570 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a545261570) (by decide +kernel) (transport p5_01324 p4_0123 a2149582850 a545261570 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a8390658 a2155874306 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155874306 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))
  · exact Or.inl (branch_weaken a8390658 a8598325250 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598325250 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r55)))
  · exact Or.inl (branch_weaken a8390658 a34368129026 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368129026) (by decide +kernel) (transport p5_14023 p4_1032 a537395714 a34368129026 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8390658 a137447344130 ((4,2),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a8390658 a549764204546 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))

def a557058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false)}

def a557090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false)}

def a557570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,1),false)}

def a559106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,1),false)}

def a565250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false)}

def a2654210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false)}

def a8945666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,3),false)}

def a34111490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,0),false)}

def a537427970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false)}

def a8590491650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,0),false)}

def a34360295426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,1),false)}

theorem r164 : RobS (insert first (PHP 5 4)) 2 (↑a557058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a557058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a557058 a557066 (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r51))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a557058 a557058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a557066 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a557058 a557090 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a557090 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a557058 a557186 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557186 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01243 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a557570 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a557570 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10243 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a559106 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a559106 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01243 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a565250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a565250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10243 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a557058 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a688130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a688130 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a557058 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a2654210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654210 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a8945666 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945666 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a557058 a34111490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111490 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a557058 a134774786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774786 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10243 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a537427970 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537427970) (by decide +kernel) (transport p5_02314 p4_0123 a2149582850 a537427970 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a557058 a2148040706 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040706 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a557058 a8590491650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491650 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r52)))
  · exact Or.inl (branch_weaken a557058 a34360295426 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360295426) (by decide +kernel) (transport p5_24013 p4_1032 a537395714 a34360295426 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a557058 a137439510530 ((4,2),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a557058 a549756370946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370946 a551912243306 (by decide +kernel) r51))

def a140024750112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024750624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024752160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024782880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a174384488480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

theorem r165 : RobS (insert first (PHP 5 4)) 2 (↑a140024750112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a140024750112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140024750112 a140024750114 (by decide +kernel) r49)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140024750112 a140024750114 ((0,0),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a140024750112 a140024750120 ((0,1),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a140024750112 a140024750112 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750112 a140024750240 ((0,3),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a140024750112 a140024750624 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140024750114 a140024750624 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a140024750112 a140024752160 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140024750120 a140024752160 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a140024750112 a140024750112 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750112 a140024782880 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140024750240 a140024782880 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a140024750112 a140024881184 ((2,0),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a140024750112 a140025274400 ((2,1),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a140024750112 a140024750112 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750112 a174392877088 ((2,3),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a140024750112 a140024750112 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750112 a140024750112 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140024750112 a140024750112 ((3,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750112 a140024750112 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750112 a148614684704 ((4,0),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a140024750112 a174384488480 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a140024750112 a140024750112 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750112 a689780564000 ((4,3),false) (by decide +kernel) (by decide +kernel) r36)

def a8634565122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634565154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634567170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634573314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634597890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a9171436034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a42994303490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r166 : RobS (insert first (PHP 5 4)) 2 (↑a8634565122 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8634565122 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8634565122 a8634565130 (by decide +kernel) r50)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565130 ((0,1),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a8634565122 a8634565154 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8634565130 a8634565154 (by decide +kernel) (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8634565122 a8634565250 ((0,3),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634567170 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8634565130 a8634567170 (by decide +kernel) (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8634565122 a8634573314 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8634565130 a8634573314 (by decide +kernel) (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8634565122 a8634597890 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8634565250 a8634597890 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inr (branch_weaken a8634565122 a8634565122 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8768782850 ((3,1),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a8634565122 a9171436034 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9171436034) (by decide +kernel) (transport p5_23014 p4_2130 a551911719530 a9171436034 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8634565122 a10782048770 ((3,3),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a42994303490 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42994303490) (by decide +kernel) (transport p5_24013 p4_1230 a551911719530 a42994303490 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8634565122 a146073518594 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a8634565122 a558390379010 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41))

def a551911719018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a552448589930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a586271457386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r167 : RobS (insert first (PHP 5 4)) 2 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911719018 a551911719530 (by decide +kernel) r57)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719018 a551911719018 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719530 ((1,0),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a551911719018 a551911721066 ((1,1),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a551911719018 a551911727210 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911850090 ((2,0),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a551911719018 a551912243306 ((2,1),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a551911719018 a551913816170 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551912243306 a551913816170 (by decide +kernel) (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551945273450 ((3,0),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a551911719018 a552045936746 ((3,1),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a551911719018 a552448589930 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a560501653610 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551945273450 a560501653610 (by decide +kernel) (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a551911719018 a586271457386 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586271457386) (by decide +kernel) (transport p5_04123 p4_1023 a551911719530 a586271457386 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551911719018 a689350672490 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552045936746 a689350672490 (by decide +kernel) (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8623620777 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false)}

def a9160491689 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a42983359145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r168 : RobS (insert first (PHP 5 4)) 2 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623620777 a8623622825 (by decide +kernel) r59)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623620777 a8623620777 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623622825 ((1,1),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a8623620777 a8623628969 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a8623620777 a8623653545 ((1,3),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8624145065 ((2,1),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a8623620777 a8625717929 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8624145065 a8625717929 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8623620777 a8632009385 ((2,3),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8757838505 ((3,1),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a8623620777 a9160491689 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9160491689) (by decide +kernel) (transport p5_03124 p4_2130 a551911719530 a9160491689 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a10771104425 ((3,3),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a42983359145 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42983359145) (by decide +kernel) (transport p5_04123 p4_1230 a551911719530 a42983359145 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a146062574249 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a8623620777 a558379434665 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47))

def a2281701376 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false)}

def a2281701378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false)}

def a2281701408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false)}

def a2281701888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false)}

def a2281703424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false)}

def a2281709568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false)}

def a2281734144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false)}

def a2281832448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false)}

def a2283798528 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false)}

def a10871635968 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,0),false)}

def a11425415682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a36641439744 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false)}

def a139720654848 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,2),false)}

theorem r169 : RobS (insert first (PHP 5 4)) 3 (↑a2281701376 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2281701376 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701376 a2281701378 (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701376 a2281701378 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2281701384 ((0,1),false) (by decide +kernel) (by decide +kernel) r91)
  · exact Or.inl (branch_weaken a2281701376 a2281701408 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701408 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a2281701376 a2281701504 ((0,3),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a2281701376 a2281701888 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701888 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_31024 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2281703424 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2281701384 a2281703424 (by decide +kernel) (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a2281701376 a2281709568 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709568 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a2281701376 a2281734144 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2281701504 a2281734144 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a2281701376 a2281832448 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2282225664 ((2,1),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a2281701376 a2283798528 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798528 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a2281701376 a2290089984 ((2,3),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a2281701376 a140024750112 ((3,0),false) (by decide +kernel) (by decide +kernel) r165)
  · exact Or.inl (branch_weaken a2281701376 a2281701376 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701376 a11425415682 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2281701376 a2281701376 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701376 a10871635968 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635968 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a36641439744 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36641439744) (by decide +kernel) (transport p5_34012 p4_1302 a522 a36641439744 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2281701376 a139720654848 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654848 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a2281701376 a552037515264 ((4,3),false) (by decide +kernel) (by decide +kernel) r60)

def a8202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false)}

def a2181038080 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false)}

def a2181038088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false)}

def a2181038112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false)}

def a2181038592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false)}

def a2181040128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false)}

def a2181046272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false)}

def a2181070848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false)}

def a2181562368 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false)}

def a2183135232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false)}

def a36540776448 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,1),false)}

def a37145282568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a139619991552 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,2),false)}

theorem r170 : RobS (insert first (PHP 5 4)) 3 (↑a2181038080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2181038080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038080 a2181038082 (by decide +kernel) r99)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038080 a2181038082 ((0,0),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a2181038080 a2181038088 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2181038112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038112 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a2181038080 a2181038208 ((0,3),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a2181038080 a2181038592 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2181038082 a2181038592 (by decide +kernel) (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a2181038080 a2181040128 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040128 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_31024 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2181046272 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046272 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a2181038080 a2181070848 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2181038208 a2181070848 (by decide +kernel) (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a2181038080 a2181169152 ((2,0),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a2181038080 a2181562368 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2183135232 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135232 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a2181038080 a2189426688 ((2,3),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a2181038080 a2181038080 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038080 a140024750112 ((3,1),false) (by decide +kernel) (by decide +kernel) r165)
  · exact Or.inl (branch_weaken a2181038080 a37145282568 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2181038080 a2181038080 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038080 a10770972672 ((4,0),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a2181038080 a36540776448 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36540776448) (by decide +kernel) (transport p5_34012 p4_0312 a8202 a36540776448 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a2181038080 a139619991552 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991552 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a2181038080 a551936851968 ((4,3),false) (by decide +kernel) (by decide +kernel) r61)

def a167772160 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false)}

def a167772192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false)}

def a167772288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false)}

def a167772672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false)}

def a167774208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false)}

def a167780352 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false)}

def a167804928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false)}

def a169869312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false)}

def a176160768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false)}

def a34527510528 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false)}

def a137606725632 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,2),false)}

def a549923586048 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,3),false)}

def a551542620288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r171 : RobS (insert first (PHP 5 4)) 3 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772160 a167772162 (by decide +kernel) r100)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772160 a167772162 ((0,0),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a167772160 a167772168 ((0,1),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a167772160 a167772192 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a167772160 a167772288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772162 a167772672 (by decide +kernel) (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a167772160 a167774208 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772168 a167774208 (by decide +kernel) (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a167772160 a167780352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780352 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a167772160 a167804928 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167903232 ((2,0),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a167772160 a168296448 ((2,1),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a167772160 a169869312 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a167772160 a176160768 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a551542620288 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a167772160 a140024750112 ((3,3),false) (by decide +kernel) (by decide +kernel) r165)
  · exact Or.inl (branch_weaken a167772160 a8757706752 ((4,0),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a167772160 a34527510528 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34527510528) (by decide +kernel) (transport p5_34012 p4_1023 a522 a34527510528 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a167772160 a137606725632 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a167772160 a549923586048 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a551903297536 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,3),false)}

def a551903297538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,3),false)}

def a551903297544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,3),false)}

def a551903297568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,3),false)}

def a551903297664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,3),false)}

def a551903298048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,3),false)}

def a551903299584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,3),false)}

def a551903305728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,3),false)}

def a551903330304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,3),false)}

def a551903428608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,3),false)}

def a551903821824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,3),false)}

def a551905394688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,3),false)}

def a551910277248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911686144 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,3),false)}

def a551911713408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

def a552440168448 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,3),false)}

def a560493232128 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,3),false)}

def a586263035904 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false),((4,3),false)}

def a689342251008 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,2),false),((4,3),false)}

theorem r172 : RobS (insert first (PHP 5 4)) 3 (↑a551903297536 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a551903297536 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551903297536 a551903297538 (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r167))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551903297536 a551903297538 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a551903297536 a551903297544 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a551903297536 a551903297568 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297568 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a551903297536 a551903297664 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a551903297536 a551903298048 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903298048 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a551903297536 a551903299584 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903299584 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a551903297536 a551903305728 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305728 a551911713408 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r167)))
  · exact Or.inl (branch_weaken a551903297536 a551903330304 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903330304 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a551903297536 a551903428608 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551903821824 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551905394688 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394688 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20143 p4_0213 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551911686144 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911686144 a551911719018 (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a551903297536 a551936851968 ((3,0),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a551903297536 a552037515264 ((3,1),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a551903297536 a552440168448 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a552440168448) (by decide +kernel) (transport p5_34012 p4_3201 a522 a552440168448 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a551903297536 a551903297536 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551903297536 a560493232128 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551936851968 a560493232128 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a551903297536 a586263035904 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a586263035904) (by decide +kernel) (transport p5_43012 p4_3102 a522 a586263035904 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a551903297536 a689342251008 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552037515264 a689342251008 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a551903297536 a551903297536 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549890031616 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,3),false)}

def a549890031624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,3),false)}

def a549890031648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,3),false)}

def a549890031744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,3),false)}

def a549890032128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,3),false)}

def a549890033664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,3),false)}

def a549890039808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,3),false)}

def a549890064384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,3),false)}

def a549890555904 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,3),false)}

def a549892128768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,3),false)}

def a549898420224 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,3),false)}

def a550426902528 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,3),false)}

def a558479966208 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,3),false)}

def a584249769984 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false),((4,3),false)}

def a687328985088 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,2),false),((4,3),false)}

def a713099315208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r173 : RobS (insert first (PHP 5 4)) 3 (↑a549890031616 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549890031616 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890031616 a549890031618 (by decide +kernel) r106)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890031616 a549890031618 ((0,0),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a549890031616 a549890031624 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549890031616 a549890031648 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a139586437128 a549890031648 (by decide +kernel) (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a549890031616 a549890031744 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890032128 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549890031618 a549890032128 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a549890031616 a549890033664 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033664 a713099315208 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549890031616 a549890039808 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a139586437128 a549890039808 (by decide +kernel) (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a549890031616 a549890064384 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064384 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890162688 ((2,0),false) (by decide +kernel) (by decide +kernel) r83)
  · exact Or.inl (branch_weaken a549890031616 a549890555904 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549890031616 a549892128768 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a139586961408 a549892128768 (by decide +kernel) (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a549890031616 a549898420224 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420224 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549923586048 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890031616 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031616 a550426902528 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a550426902528) (by decide +kernel) (transport p5_34012 p4_1230 a8202 a550426902528 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549890031616 a552037515264 ((3,3),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a549890031616 a558479966208 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966208 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549890031616 a584249769984 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584249769984) (by decide +kernel) (transport p5_43012 p4_1302 a522 a584249769984 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549890031616 a687328985088 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985088 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a549890031616 a549890031616 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789368320 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,3),false)}

def a549789368322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,3),false)}

def a549789368352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,3),false)}

def a549789368448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,3),false)}

def a549789368832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,3),false)}

def a549789370368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,3),false)}

def a549789376512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,3),false)}

def a549789401088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,3),false)}

def a549789499392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,3),false)}

def a549791465472 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,3),false)}

def a549797756928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,3),false)}

def a550326239232 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,3),false)}

def a558379302912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,3),false)}

def a584149106688 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false),((4,3),false)}

def a687228321792 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,2),false),((4,3),false)}

def a725883159042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r174 : RobS (insert first (PHP 5 4)) 3 (↑a549789368320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549789368320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789368320 a549789368322 (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789368320 a549789368322 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789368328 ((0,1),false) (by decide +kernel) (by decide +kernel) r104)
  · exact Or.inl (branch_weaken a549789368320 a549789368352 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10737418248 a549789368352 (by decide +kernel) (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a549789368320 a549789368448 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789368832 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368832 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_41023 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789370368 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549789368328 a549789370368 (by decide +kernel) (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549789368320 a549789376512 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a10737418248 a549789376512 (by decide +kernel) (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a549789368320 a549789401088 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401088 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789499392 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789892608 ((2,1),false) (by decide +kernel) (by decide +kernel) r81)
  · exact Or.inl (branch_weaken a549789368320 a549791465472 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10737942528 a549791465472 (by decide +kernel) (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a549789368320 a549797756928 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789368320 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368320 a549923586048 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a550326239232 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a550326239232) (by decide +kernel) (transport p5_34012 p4_0231 a8202 a550326239232 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549789368320 a551936851968 ((3,3),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a549789368320 a558379302912 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10770972672 a558379302912 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a549789368320 a584149106688 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584149106688) (by decide +kernel) (transport p5_43012 p4_1302 a8202 a584149106688 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549789368320 a687228321792 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321792 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789368320 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137573171200 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,2),false)}

def a137573171208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,2),false)}

def a137573171232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,2),false)}

def a137573171712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,2),false)}

def a137573173248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,2),false)}

def a137573179392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,2),false)}

def a137573203968 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,2),false)}

def a137573695488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,2),false)}

def a137575268352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,2),false)}

def a138110042112 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,2),false)}

def a146163105792 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,2),false)}

def a171932909568 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false),((4,2),false)}

theorem r175 : RobS (insert first (PHP 5 4)) 3 (↑a137573171200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137573171200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171200 a137573171202 (by decide +kernel) r109)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171200 a137573171202 ((0,0),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a137573171200 a137573171208 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137573171200 a137573171232 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171232 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137573171200 a137573171328 ((0,3),false) (by decide +kernel) (by decide +kernel) r89)
  · exact Or.inl (branch_weaken a137573171200 a137573171712 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573171202 a137573171712 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a137573171200 a137573173248 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173248 a713099315208 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137573171200 a137573179392 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179392 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137573171200 a137573203968 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573171328 a137573203968 (by decide +kernel) (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a137573171200 a137573302272 ((2,0),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a137573171200 a137573695488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137573171200 a137575268352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268352 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137573171200 a137581559808 ((2,3),false) (by decide +kernel) (by decide +kernel) r79)
  · exact Or.inl (branch_weaken a137573171200 a137606725632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137573171200 a137573171200 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171200 a138110042112 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a138110042112) (by decide +kernel) (transport p5_34012 p4_2103 a522 a138110042112 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137573171200 a139720654848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654848 a140024750112 (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a137573171200 a146163105792 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105792 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))
  · exact Or.inl (branch_weaken a137573171200 a171932909568 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171932909568) (by decide +kernel) (transport p5_43012 p4_1203 a522 a171932909568 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137573171200 a137573171200 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171200 a687328985088 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985088 a713099315208 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750112 a713099315208 (by decide +kernel) (by decide +kernel) r165)))

#print axioms r175

end RUPResearch.KernelDominance8
