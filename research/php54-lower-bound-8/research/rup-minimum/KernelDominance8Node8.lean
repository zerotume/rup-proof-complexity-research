import KernelDominance8Node7

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8388744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false)}

def a8389256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,3),false)}

def a8390792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,3),false)}

def a8396936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false)}

def a8421512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false)}

def a10485896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((2,3),false)}

def a545259656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,2),false)}

def a8598323336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,0),false)}

def a34368127112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,1),false)}

def a137447342216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,2),false)}

def a137986318490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

theorem r128 : RobS (insert first (PHP 5 4)) 2 (↑a8388744 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8388744 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388744 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388744 a137986318490 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8388744 a8388744 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a8632009385 ((0,2),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a8388744 a8388744 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a8389256 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389256 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a8388744 a8390792 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390792 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a8388744 a8396936 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396936 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a8388744 a8421512 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421512 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a8519816 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519816 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8388744 a8913032 ((2,1),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a8388744 a10485896 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485896 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a8388744 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a41943176 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943176 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8388744 a142606472 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606472 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a545259656 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a545259656) (by decide +kernel) (transport p5_02314 p4_3120 a2097674 a545259656 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8388744 a2155872392 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872392 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))
  · exact Or.inl (branch_weaken a8388744 a8598323336 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323336 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8388744 a34368127112 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368127112) (by decide +kernel) (transport p5_04213 p4_1302 a524810 a34368127112 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a8388744 a137447342216 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342216 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a549764202632 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202632 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r56)))

def a131082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false)}

def a133130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false)}

def a139274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false)}

def a163850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false)}

def a2228234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,2),false)}

def a537001994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,2),false)}

def a34359869450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,1),false)}

def a137439084554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,2),false)}

def a137978060954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a549755944970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,3),false)}

theorem r129 : RobS (insert first (PHP 5 4)) 2 (↑a131082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131082 a551911850090 (by decide +kernel) r54)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131082 a131082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a131082 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a551911850090 ((0,2),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a131082 a137978060954 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a131082 a131594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a133130 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a139274 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a163850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131082 a131082 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a655370 ((2,1),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a131082 a2228234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228234 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a8519690 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131082 a33685514 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r59)))
  · exact Or.inl (branch_weaken a131082 a134348810 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a537001994 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537001994) (by decide +kernel) (transport p5_02314 p4_0123 a2097674 a537001994 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a131082 a2147614730 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131082 a8590065674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r59)))
  · exact Or.inl (branch_weaken a131082 a34359869450 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359869450) (by decide +kernel) (transport p5_02413 p4_0123 a524810 a34359869450 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a131082 a137439084554 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131082 a549755944970 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r54))

def a8388738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false)}

def a8389250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,3),false)}

def a8390786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false)}

def a8396930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,3),false)}

def a8421506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false)}

def a10485890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((2,3),false)}

def a142606466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,1),false)}

def a545259650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,2),false)}

def a8598323330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,0),false)}

def a34368127106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,1),false)}

def a137447342210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,2),false)}

def a549764202626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,3),false)}

theorem r130 : RobS (insert first (PHP 5 4)) 2 (↑a8388738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8388738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388738 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388738 a8388738 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a137986318490 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8388738 a34502871206 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8388738 a8388738 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a8389250 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389250 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))
  · exact Or.inl (branch_weaken a8388738 a8390786 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390786 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))
  · exact Or.inl (branch_weaken a8388738 a8396930 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396930 a551911713410 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))
  · exact Or.inl (branch_weaken a8388738 a8421506 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421506 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a8519810 ((2,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a8388738 a8913026 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a10485890 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485890 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a8388738 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a41943170 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943170 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a142606466 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606466 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a545259650 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a545259650) (by decide +kernel) (transport p5_02314 p4_3021 a2097674 a545259650 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8388738 a2155872386 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872386 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))
  · exact Or.inl (branch_weaken a8388738 a8598323330 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323330 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0213 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a34368127106 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368127106) (by decide +kernel) (transport p5_02413 p4_3012 a2097674 a34368127106 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8388738 a137447342210 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342210 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a549764202626 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202626 a551911713410 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r57)))

def a131202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false)}

def a131714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false)}

def a133250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,0),false)}

def a139394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,0),false)}

def a163970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false)}

def a2228354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,2),false)}

def a134348930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,1),false)}

def a537002114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,2),false)}

def a8590065794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,0),false)}

def a34359869570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,1),false)}

def a137439084674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,2),false)}

def a549755945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,3),false)}

theorem r131 : RobS (insert first (PHP 5 4)) 2 (↑a131202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131202 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131202 a131202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a137978060954 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a131202 a34494613670 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a131202 a131202 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a131714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131714 a11425415810 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415810) (by decide +kernel) (transport p5_30124 p4_3120 a551911719530 a11425415810 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a133250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133250 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a139394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139394 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a163970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163970 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a131202 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a655490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655490 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a2228354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228354 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a8519810 ((2,3),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a131202 a33685634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685634 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r58)))
  · exact Or.inl (branch_weaken a131202 a134348930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a537002114 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537002114) (by decide +kernel) (transport p5_02314 p4_0321 a2097674 a537002114 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a131202 a2147614850 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614850 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a8590065794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065794 a8623663490 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r58)))
  · exact Or.inl (branch_weaken a131202 a34359869570 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359869570) (by decide +kernel) (transport p5_02413 p4_0312 a2097674 a34359869570 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a131202 a137439084674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084674 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a549755945090 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20143 p4_0213 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137447342088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,2),false)}

def a137447342090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,2),false)}

def a137447342120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((4,2),false)}

def a137447342600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((4,2),false)}

def a137447344136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447350280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,2),false)}

def a137447374856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((4,2),false)}

def a137447473160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,2),false)}

def a137449439240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,2),false)}

def a137984213000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,2),false)}

def a146037276680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,2),false)}

def a171807080456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,1),false),((4,2),false)}

def a687203155976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,2),false),((4,3),false)}

theorem r132 : RobS (insert first (PHP 5 4)) 2 (↑a137447342088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137447342088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447342088 a137447342090 (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552045936746 a689350672490 (by decide +kernel) (by decide +kernel) r43)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447342088 a137447342090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552045936746 a689350672490 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a137447342120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342120 a689350672490 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552045936746 a689350672490 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a137447342088 a137447342216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342216 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a137447342600 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137447344130 a137447342600 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a137447342088 a137447344136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447344136 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a137447342088 a137447350280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350280 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a137447374856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374856 a689350672490 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552045936746 a689350672490 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a137447342088 a137447473160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473160 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a137447866376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866376 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a137447342088 a137449439240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439240 a137986318490 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137986318490) (by decide +kernel) (transport p5_02134 p4_3012 a551911719530 a137986318490 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a137480896520 ((3,0),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a137447342088 a137581559816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559816 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a137447342088 a137984213000 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137984213000) (by decide +kernel) (transport p5_34021 p4_2130 a537395714 a137984213000 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a137447342088 a139594825736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825736 a689350672490 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552045936746 a689350672490 (by decide +kernel) (by decide +kernel) r43)))
  · exact Or.inl (branch_weaken a137447342088 a146037276680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276680 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a137447342088 a171807080456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171807080456) (by decide +kernel) (transport p5_40213 p4_1230 a2097674 a171807080456 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a687203155976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155976 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))

def a137439084552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,2),false)}

def a137439084584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,2),false)}

def a137439084680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,2),false)}

def a137439085064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((4,2),false)}

def a137439086600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((4,2),false)}

def a137439092744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,2),false)}

def a137441181704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,2),false)}

def a137975955464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,2),false)}

def a146029019144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false),((4,2),false)}

def a171798822920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false),((4,2),false)}

def a687194898440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,2),false),((4,3),false)}

theorem r133 : RobS (insert first (PHP 5 4)) 2 (↑a137439084552 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439084552 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439084552 a137439084554 (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439084552 a137439084554 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a137439084584 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084584 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a137439084552 a137439084680 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084680 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137439085064 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439085064 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a137439084552 a137439086600 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439086600 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137439092744 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092744 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137439117320 ((1,3),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a137439608840 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608840 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137441181704 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181704 a137978060954 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978060954) (by decide +kernel) (transport p5_02134 p4_0132 a551911719530 a137978060954 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137447473160 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473160 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137472638984 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638984 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a137439084552 a137573302280 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302280 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084552 a137975955464 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137975955464) (by decide +kernel) (transport p5_34201 p4_2013 a537395714 a137975955464 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a137439084552 a139586568200 ((3,3),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a137439084552 a146029019144 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019144 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r48)))
  · exact Or.inl (branch_weaken a137439084552 a171798822920 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798822920) (by decide +kernel) (transport p5_40213 p4_1203 a2097674 a171798822920 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137439084552 a137439084552 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084552 a687194898440 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898440 a725883159050 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159050) (by decide +kernel) (transport p5_40123 p4_1230 a551911719530 a725883159050 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137439477888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,2),false)}

def a137439477890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,2),false)}

def a137439477920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((4,2),false)}

def a137439478400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((4,2),false)}

def a137439479936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((4,2),false)}

def a137439486080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((4,2),false)}

def a137439510656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439608960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a137441575040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((4,2),false)}

def a137976348800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,2),false)}

def a146029412480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,2),false)}

def a171799216256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,1),false),((4,2),false)}

def a687195291776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r134 : RobS (insert first (PHP 5 4)) 2 (↑a137439477888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439477888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477888 a137439477890 (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477888 a137439477890 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439477896 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477896 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439477920 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477920 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a137439478400 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439510530 a137439478400 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a137439477888 a137439479936 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479936 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439486080 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439486080 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439510656 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439510656 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439608960 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608960 a137985925280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925280) (by decide +kernel) (transport p5_20134 p4_3012 a551911719530 a137985925280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a137441575040 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441575040 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137447866496 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866496 a137985925280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925280) (by decide +kernel) (transport p5_20134 p4_3012 a551911719530 a137985925280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137473032320 ((3,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a137439477888 a137573695616 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695616 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137976348800 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137976348800) (by decide +kernel) (transport p5_34201 p4_2130 a537395714 a137976348800 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a137439477888 a139586961536 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961536 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a146029412480 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412480 a713099315336 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750240 a713099315336 (by decide +kernel) (by decide +kernel) r45)))
  · exact Or.inl (branch_weaken a137439477888 a171799216256 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171799216256) (by decide +kernel) (transport p5_42013 p4_1230 a2097674 a171799216256 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a687195291776 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291776 a713099315336 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750240 a713099315336 (by decide +kernel) (by decide +kernel) r45)))

def a137439477762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,2),false)}

def a137439477794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,2),false)}

def a137439478274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((4,2),false)}

def a137439479810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,2),false)}

def a137439485954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,2),false)}

def a137441574914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((4,2),false)}

def a137447866370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((4,2),false)}

def a137976348674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,2),false)}

def a146029412354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,2),false)}

def a171799216130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false),((4,2),false)}

def a687195291650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r135 : RobS (insert first (PHP 5 4)) 2 (↑a137439477762 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439477762 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477762 a137439477770 (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a137439477770 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137439477794 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477794 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137439477890 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137439478274 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439478274 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137439477762 a137439479810 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479810 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137439485954 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439485954 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137439510530 ((1,3),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a137439477762 a137439608834 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608834 a137985925154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a137441574914 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574914 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137447866370 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866370 a137985925154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137985925154) (by decide +kernel) (transport p5_20134 p4_0132 a551911719530 a137985925154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137473032194 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032194 a146073518594 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8768782850 a146073518594 (by decide +kernel) (by decide +kernel) r39)))
  · exact Or.inl (branch_weaken a137439477762 a137573695490 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695490 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477762 a137976348674 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137976348674) (by decide +kernel) (transport p5_34021 p4_2013 a537395714 a137976348674 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a137439477762 a139586961410 ((3,3),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a137439477762 a146029412354 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412354 a713099315210 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750114 a713099315210 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a137439477762 a171799216130 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171799216130) (by decide +kernel) (transport p5_42013 p4_1203 a2097674 a171799216130 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137439477762 a137439477762 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477762 a687195291650 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291650 a713099315210 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750114 a713099315210 (by decide +kernel) (by decide +kernel) r49)))

def a134348928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false)}

def a134348960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,1),false)}

def a134349440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,1),false)}

def a134350976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,1),false)}

def a134357120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,1),false)}

def a134381696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,1),false)}

def a136446080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,1),false)}

def a671219840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,2),false)}

def a8724283520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,0),false)}

def a34494087296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,1),false)}

theorem r136 : RobS (insert first (PHP 5 4)) 2 (↑a134348928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134348928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348928 a134348930 (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348928 a134348930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134348936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348936 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134348928 a134348960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348960 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a134349440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349440 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134348928 a134350976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350976 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134357120 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a137439117320 a134357120 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a134348928 a134381696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381696 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a134873216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873216 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a136446080 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136446080 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20143 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a142737536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737536 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20143 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a167903360 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903360 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a671219840 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a671219840) (by decide +kernel) (transport p5_32014 p4_1203 a8396810 a671219840 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a134348928 a2281832576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832576 a11425415810 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415810) (by decide +kernel) (transport p5_30124 p4_3120 a551911719530 a11425415810 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a8724283520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283520 a8757838505 (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a134348928 a34494087296 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494087296) (by decide +kernel) (transport p5_34201 p4_1032 a537395714 a34494087296 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a134348928 a137573302400 ((4,2),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a134348928 a549890162816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a142606338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false)}

def a142606370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,1),false)}

def a142606850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((3,1),false)}

def a142608386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false)}

def a142614530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false)}

def a142639106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,1),false)}

def a144703490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,1),false)}

def a679477250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,2),false)}

def a8732540930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a34502344706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r137 : RobS (insert first (PHP 5 4)) 2 (↑a142606338 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a142606338 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142606338 a142606346 (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) r43))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142606338 a142606338 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a142606346 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a142606338 a142606370 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606370 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a142606338 a142606466 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606466 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142606850 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606850 a8768782850 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a142606338 a142608386 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608386 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142614530 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137447344130 a142614530 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a142606338 a142639106 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639106 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a142606338 a142737410 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737410 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a143130626 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502871206) (by decide +kernel) (transport p5_02143 p4_3021 a551911719530 a34502871206 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a144703490 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703490 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20143 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142606338 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a176160770 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160770 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142606338 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a679477250 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a679477250) (by decide +kernel) (transport p5_30214 p4_1203 a8396810 a679477250 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a142606338 a2290089986 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089986 a552045936746 (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a142606338 a8732540930 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540930 a8768782850 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken a142606338 a34502344706 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34502344706) (by decide +kernel) (transport p5_34021 p4_1032 a537395714 a34502344706 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a142606338 a137581559810 ((4,2),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a142606338 a549898420226 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420226 a552045936746 (by decide +kernel) r43))

def a8590459008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false)}

def a8590459010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,0),false)}

def a8590459040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((4,0),false)}

def a8590459520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((4,0),false)}

def a8590461056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((4,0),false)}

def a8590467200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((4,0),false)}

def a8590491776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((4,0),false)}

def a8592556160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((4,0),false)}

def a8724676736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((4,0),false)}

def a9127329920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a42950197376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,1),false)}

def a43084417190 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a558346272896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,3),false)}

theorem r138 : RobS (insert first (PHP 5 4)) 2 (↑a8590459008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590459008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590459008 a8590459010 (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590459008 a8590459010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590459016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459016 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590459008 a8590459040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459040 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a8590459520 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459520 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590459008 a8590461056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590461056 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590467200 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a35684360 a8590467200 (by decide +kernel) (by decide +kernel) r27))
  · exact Or.inl (branch_weaken a8590459008 a8590491776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491776 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590590080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590080 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a8592556160 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556160 a8634565250 (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a8590459008 a8598847616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847616 a8634565250 (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a8590459008 a8624013440 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013440 a8624145065 (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a8590459008 a8724676736 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676736 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a9127329920 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9127329920) (by decide +kernel) (transport p5_42301 p4_0123 a2149582850 a9127329920 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a8590459008 a10737942656 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942656 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0213 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a42950197376 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42950197376) (by decide +kernel) (transport p5_42013 p4_1032 a2097674 a42950197376 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8590459008 a146029412480 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412480 a713099315336 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750240 a713099315336 (by decide +kernel) (by decide +kernel) r45)))
  · exact Or.inl (branch_weaken a8590459008 a558346272896 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272896 a713099315336 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750240 a713099315336 (by decide +kernel) (by decide +kernel) r45)))

def a549755944968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,3),false)}

def a549755945000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,3),false)}

def a549755945480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((4,3),false)}

def a549755947016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((4,3),false)}

def a549755953160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755977736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,3),false)}

def a549764333576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,3),false)}

def a550292815880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a558345879560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false),((4,3),false)}

def a584115683336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,1),false),((4,3),false)}

theorem r139 : RobS (insert first (PHP 5 4)) 2 (↑a549755944968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755944968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755944968 a549755944970 (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r54))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755944968 a549755944970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944968 a549755945000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945000 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a549755944968 a549755945096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945096 a558379434665 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a549755944968 a549755945480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945480 a558379434665 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a549755944968 a549755947016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947016 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549755953160 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2147622920 a549755953160 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a549755944968 a549755977736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977736 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944968 a549756469256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469256 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549758042120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042120 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549764333576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333576 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a549755944968 a549789499400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499400 a558379434665 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a549755944968 a549890162696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162696 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a550292815880 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550292815880) (by decide +kernel) (transport p5_20341 p4_0123 a2149582850 a550292815880 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a549755944968 a551903428616 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428616 a551911850090 (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a549755944968 a558345879560 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879560 a558379434665 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10771104425 a558379434665 (by decide +kernel) (by decide +kernel) r47)))
  · exact Or.inl (branch_weaken a549755944968 a584115683336 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115683336) (by decide +kernel) (transport p5_40213 p4_1302 a2097674 a584115683336 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549755944968 a687194898440 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898440 a725883159050 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159050) (by decide +kernel) (transport p5_40123 p4_1230 a551911719530 a725883159050 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944968 a549755944968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8598323208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false)}

def a8598323240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((4,0),false)}

def a8598323720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((4,0),false)}

def a8598325256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((4,0),false)}

def a8598331400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598355976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((4,0),false)}

def a8598454280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,0),false)}

def a8732540936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a9135194120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a42958061576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,1),false)}

def a558354137096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,3),false)}

theorem r140 : RobS (insert first (PHP 5 4)) 2 (↑a8598323208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8598323208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598323208 a8598323210 (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551945273450 a560501653610 (by decide +kernel) (by decide +kernel) r44)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598323208 a8598323210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551945273450 a560501653610 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a8598323240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323240 a560501653610 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551945273450 a560501653610 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8598323208 a8598323336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323336 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8598323208 a8598323720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323720 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8598323208 a8598325256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598325256 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a8598323208 a8598331400 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a41951240 a8598331400 (by decide +kernel) (by decide +kernel) r29))
  · exact Or.inl (branch_weaken a8598323208 a8598355976 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355976 a560501653610 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551945273450 a560501653610 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8598323208 a8598454280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454280 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8598323208 a8598847496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847496 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a8598323208 a8600420360 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420360 a8634565130 (by decide +kernel) r50))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a8631877640 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877640 a8632009385 (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a8598323208 a8732540936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540936 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a8598323208 a9135194120 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9135194120) (by decide +kernel) (transport p5_40321 p4_0123 a2149582850 a9135194120 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a8598323208 a10745806856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806856 a560501653610 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551945273450 a560501653610 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a42958061576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42958061576) (by decide +kernel) (transport p5_40213 p4_1032 a2097674 a42958061576 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8598323208 a146037276680 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276680 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))
  · exact Or.inl (branch_weaken a8598323208 a558354137096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137096 a713644574728 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a174392877088 a713644574728 (by decide +kernel) (by decide +kernel) r42)))

def a549756338178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,3),false)}

def a549756338210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,3),false)}

def a549756338306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,3),false)}

def a549756338690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((4,3),false)}

def a549756340226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,3),false)}

def a549756346370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756370946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,3),false)}

def a549758435330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((4,3),false)}

def a550293209090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a558346272770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a584116076546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false),((4,3),false)}

theorem r141 : RobS (insert first (PHP 5 4)) 2 (↑a549756338178 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549756338178 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338178 a549756338186 (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r51))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338178 a549756338186 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549756338178 a549756338210 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338210 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549756338178 a549756338306 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338306 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338690 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338690 a558390379010 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41)))
  · exact Or.inl (branch_weaken a549756338178 a549756340226 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756346370 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2149582850 a549756346370 (by decide +kernel) (by decide +kernel) r30))
  · exact Or.inl (branch_weaken a549756338178 a549756370946 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370946 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549756338178 a549756469250 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469250 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338178 a549758435330 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435330 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20143 p4_0213 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a549764726786 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549756338178 a549789892610 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10782048770 a558390379010 (by decide +kernel) (by decide +kernel) r41)))
  · exact Or.inl (branch_weaken a549756338178 a549890555906 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555906 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338178 a550293209090 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550293209090) (by decide +kernel) (transport p5_02341 p4_0123 a2149582850 a550293209090 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a549756338178 a551903821826 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821826 a551912243306 (by decide +kernel) r51))
  · exact Or.inl (branch_weaken a549756338178 a558346272770 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272770 a713099315210 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750114 a713099315210 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a549756338178 a584116076546 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584116076546) (by decide +kernel) (transport p5_42013 p4_1302 a2097674 a584116076546 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549756338178 a687195291650 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291650 a713099315210 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a140024750114 a713099315210 (by decide +kernel) (by decide +kernel) r49)))
  · exact Or.inl (branch_weaken a549756338178 a549756338178 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a33587208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false)}

def a33587240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,0),false)}

def a33587336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,0),false)}

def a33587720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,0),false)}

def a33589256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,0),false)}

def a33595400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false)}

def a33718280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false)}

def a34111496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,0),false)}

def a570458120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,2),false)}

def a2181070856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,3),false)}

def a8623521800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,0),false)}

def a34393325576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,1),false)}

theorem r142 : RobS (insert first (PHP 5 4)) 2 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33587208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33587208 a33587210 (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r44))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33587208 a33587210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33587240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587240 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a33587208 a33587336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a33587208 a33587720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587720 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33589256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33589256 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r59)))
  · exact Or.inl (branch_weaken a33587208 a33595400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a33718280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718280 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r59)))
  · exact Or.inl (branch_weaken a33587208 a34111496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111496 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a35684360 ((2,2),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a33587208 a41975816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975816 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a33587208 a33587208 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33587208 a167804936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528077320) (by decide +kernel) (transport p5_13024 p4_0231 a551911719530 a34528077320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33587208 a570458120 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a570458120) (by decide +kernel) (transport p5_30124 p4_0213 a8396810 a570458120 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a33587208 a2181070856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070856 a551945273450 (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a33587208 a8623521800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r59)))
  · exact Or.inl (branch_weaken a33587208 a34393325576 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393325576) (by decide +kernel) (transport p5_04312 p4_1032 a537395714 a34393325576 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a33587208 a137472540680 ((4,2),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a33587208 a549789401096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401096 a551945273450 (by decide +kernel) r44))

def a32904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false)}

def a33416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,3),false)}

def a41096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((1,3),false)}

def a163976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false)}

def a2130056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false)}

def a536903816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,2),false)}

def a8589967496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,0),false)}

def a34359771272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,1),false)}

def a137438986376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,2),false)}

def a137977962650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r143 : RobS (insert first (PHP 5 4)) 2 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32904 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32904 a137977962650 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32904 a32904 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a8623653545 ((0,2),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a32904 a32904 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a33416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33416 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a34952 ((1,1),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a32904 a41096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41096 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a32904 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a163976 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163976 a8623653545 (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a32904 a557192 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557192 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a2130056 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130056 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a8421512 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421512 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a33587336 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a32904 a134250632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10243 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a536903816 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a536903816) (by decide +kernel) (transport p5_01324 p4_3120 a2097674 a536903816 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32904 a2147516552 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516552 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a8589967496 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a32904 a34359771272 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771272) (by decide +kernel) (transport p5_04123 p4_1302 a524810 a34359771272 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a32904 a137438986376 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986376 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a549755846792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r143

end RUPResearch.KernelDominance8
