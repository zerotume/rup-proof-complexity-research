import KernelDominance6Node26

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8388744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false)}

def a8389256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,3),false)}

def a8390792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,3),false)}

def a8396936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false)}

def a8421512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false)}

theorem r432 : RobS (insert first (PHP 5 4)) 2 (↑a8388744 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8388744 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388744 a137986318490 (by decide +kernel) r158)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388744 a137986318490 ((0,0),false) (by decide +kernel) (by decide +kernel) r158)
  · exact Or.inl (branch_weaken a8388744 a8388744 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a8632009385 ((0,2),false) (by decide +kernel) (by decide +kernel) r186)
  · exact Or.inl (branch_weaken a8388744 a8388744 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a8389256 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389256 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a8388744 a8390792 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390792 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a8388744 a8396936 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396936 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a8388744 a8421512 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421512 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a8519816 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519816 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8388744 a8913032 ((2,1),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a8388744 a10485896 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485896 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8388744 a8388744 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388744 a41943176 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943176 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8388744 a142606472 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606472 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a545259656 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259656 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8388744 a2155872392 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872392 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a8388744 a8598323336 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323336 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8388744 a34368127112 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127112 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388744 a137447342216 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342216 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8388744 a549764202632 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202632 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))

def a8388738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false)}

def a8389250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,3),false)}

def a8390786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false)}

def a8396930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,3),false)}

def a8421506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false)}

theorem r433 : RobS (insert first (PHP 5 4)) 2 (↑a8388738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8388738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388738 a137986318490 (by decide +kernel) r158)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388738 a8388738 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a137986318490 ((0,1),false) (by decide +kernel) (by decide +kernel) r158)
  · exact Or.inl (branch_weaken a8388738 a34502871206 ((0,2),false) (by decide +kernel) (by decide +kernel) r185)
  · exact Or.inl (branch_weaken a8388738 a8388738 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a8389250 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389250 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8388738 a8390786 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390786 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8388738 a8396930 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396930 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8388738 a8421506 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421506 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a8519810 ((2,0),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a8388738 a8913026 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8388738 a10485890 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485890 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8388738 a8388738 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388738 a41943170 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943170 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a142606466 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606466 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8388738 a545259650 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259650 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8388738 a2155872386 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872386 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8388738 a8598323330 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323330 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8388738 a34368127106 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127106 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8388738 a137447342210 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342210 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8388738 a549764202626 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202626 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))

def a2097312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false)}

def a2097824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((2,2),false)}

def a2099360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((2,2),false)}

def a2105504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false)}

def a2130080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,2),false)}

theorem r434 : RobS (insert first (PHP 5 4)) 2 (↑a2097312 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2097312 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097312 a34496579750 (by decide +kernel) r187)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097312 a34496579750 ((0,0),false) (by decide +kernel) (by decide +kernel) r187)
  · exact Or.inl (branch_weaken a2097312 a8625717929 ((0,1),false) (by decide +kernel) (by decide +kernel) r189)
  · exact Or.inl (branch_weaken a2097312 a2097312 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097312 a2097312 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097312 a2097824 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097824 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a2097312 a2099360 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099360 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a2097312 a2105504 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105504 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097312 a2130080 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130080 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a2097312 a2228384 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228384 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2097312 a2621600 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621600 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2097312 a2097312 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097312 a10485920 ((2,3),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a2097312 a35651744 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651744 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2097312 a136315040 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315040 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2097312 a538968224 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968224 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a2097312 a2149580960 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580960 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097312 a8592031904 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031904 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2097312 a34361835680 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835680 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2097312 a137441050784 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050784 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a2097312 a549757911200 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911200 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2097192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false)}

def a2097704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,2),false)}

def a2099240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,2),false)}

def a2105384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false)}

def a2129960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,2),false)}

theorem r435 : RobS (insert first (PHP 5 4)) 2 (↑a2097192 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2097192 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097192 a551913816170 (by decide +kernel) r157)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097192 a551913816170 ((0,0),false) (by decide +kernel) (by decide +kernel) r157)
  · exact Or.inl (branch_weaken a2097192 a2097192 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097192 a2097192 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097192 a8625717929 ((0,3),false) (by decide +kernel) (by decide +kernel) r189)
  · exact Or.inl (branch_weaken a2097192 a2097704 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097704 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2097192 a2099240 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099240 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2097192 a2105384 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105384 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097192 a2129960 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129960 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2097192 a2228264 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228264 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2097192 a2621480 ((2,1),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a2097192 a2097192 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097192 a10485800 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485800 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2097192 a35651624 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651624 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2097192 a136314920 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314920 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097192 a538968104 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968104 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2097192 a2149580840 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580840 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2097192 a8592031784 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031784 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2097192 a34361835560 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835560 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097192 a137441050664 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050664 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2097192 a549757911080 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911080 a551913816170 (by decide +kernel) r157))

def a2097186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false)}

def a2097698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,2),false)}

def a2099234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false)}

def a2105378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false)}

def a2129954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,2),false)}

theorem r436 : RobS (insert first (PHP 5 4)) 2 (↑a2097186 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2097186 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097186 a551913816170 (by decide +kernel) r157)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097186 a2097186 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097186 a551913816170 ((0,1),false) (by decide +kernel) (by decide +kernel) r157)
  · exact Or.inl (branch_weaken a2097186 a2097186 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097186 a34496579750 ((0,3),false) (by decide +kernel) (by decide +kernel) r187)
  · exact Or.inl (branch_weaken a2097186 a2097698 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097698 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2097186 a2099234 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2097186 a2105378 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105378 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097186 a2129954 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129954 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2097186 a2228258 ((2,0),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a2097186 a2621474 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621474 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2097186 a2097186 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097186 a10485794 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485794 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2097186 a35651618 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651618 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097186 a136314914 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314914 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2097186 a538968098 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968098 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2097186 a2149580834 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580834 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2097186 a8592031778 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031778 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2097186 a34361835554 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835554 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2097186 a137441050658 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050658 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2097186 a549757911074 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911074 a551913816170 (by decide +kernel) r157))

def a524424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false)}

def a524936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,1),false)}

def a526472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false)}

def a532616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,1),false)}

def a557192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,1),false)}

theorem r437 : RobS (insert first (PHP 5 4)) 2 (↑a524424 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524424 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524424 a137978454170 (by decide +kernel) r161)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524424 a137978454170 ((0,0),false) (by decide +kernel) (by decide +kernel) r161)
  · exact Or.inl (branch_weaken a524424 a524424 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a8624145065 ((0,2),false) (by decide +kernel) (by decide +kernel) r190)
  · exact Or.inl (branch_weaken a524424 a524424 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a524936 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524936 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a524424 a526472 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526472 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a524424 a532616 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532616 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524424 a557192 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557192 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a524424 a655496 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655496 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a524424 a524424 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524424 a2621576 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621576 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524424 a8913032 ((2,3),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a524424 a34078856 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078856 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a524424 a134742152 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742152 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a524424 a537395336 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395336 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524424 a2148008072 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008072 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524424 a8590459016 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459016 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a524424 a34360262792 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262792 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a524424 a137439477896 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477896 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524424 a549756338312 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338312 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a524328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false)}

def a524840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,1),false)}

def a526376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false)}

def a532520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,1),false)}

def a557096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false)}

theorem r438 : RobS (insert first (PHP 5 4)) 2 (↑a524328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524328 a551912243306 (by decide +kernel) r160)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524328 a551912243306 ((0,0),false) (by decide +kernel) (by decide +kernel) r160)
  · exact Or.inl (branch_weaken a524328 a524328 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a524328 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a8624145065 ((0,3),false) (by decide +kernel) (by decide +kernel) r190)
  · exact Or.inl (branch_weaken a524328 a524840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524840 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a524328 a526376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a524328 a532520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532520 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a524328 a557096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557096 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a524328 a655400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655400 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a524328 a524328 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a2621480 ((2,2),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a524328 a8912936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912936 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a524328 a34078760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078760 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a524328 a134742056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a524328 a537395240 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395240 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a524328 a2148007976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007976 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a524328 a8590458920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458920 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a524328 a34360262696 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262696 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a524328 a137439477800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477800 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a524328 a549756338216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338216 a551912243306 (by decide +kernel) r160))

def a524298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false)}

def a524810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,1),false)}

def a526346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false)}

def a532490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,1),false)}

def a557066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,1),false)}

theorem r439 : RobS (insert first (PHP 5 4)) 2 (↑a524298 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524298 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524298 a551912243306 (by decide +kernel) r160)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524298 a524298 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a524298 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a551912243306 ((0,2),false) (by decide +kernel) (by decide +kernel) r160)
  · exact Or.inl (branch_weaken a524298 a137978454170 ((0,3),false) (by decide +kernel) (by decide +kernel) r161)
  · exact Or.inl (branch_weaken a524298 a524810 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a524298 a526346 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a524298 a532490 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532490 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524298 a557066 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a524298 a655370 ((2,0),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a524298 a524298 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a2621450 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524298 a8912906 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912906 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a524298 a34078730 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a524298 a134742026 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742026 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a524298 a537395210 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395210 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524298 a2148007946 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a524298 a8590458890 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a34360262666 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360262666 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a524298 a137439477770 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a524298 a549756338186 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) r160))

def a131202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false)}

def a131714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false)}

def a133250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,0),false)}

def a139394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,0),false)}

def a163970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false)}

theorem r440 : RobS (insert first (PHP 5 4)) 2 (↑a131202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131202 a137978060954 (by decide +kernel) r164)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131202 a131202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a137978060954 ((0,1),false) (by decide +kernel) (by decide +kernel) r164)
  · exact Or.inl (branch_weaken a131202 a34494613670 ((0,2),false) (by decide +kernel) (by decide +kernel) r188)
  · exact Or.inl (branch_weaken a131202 a131202 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a131714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131714 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a131202 a133250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133250 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a131202 a139394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139394 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a131202 a163970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163970 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a131202 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131202 a655490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655490 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a131202 a2228354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228354 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a131202 a8519810 ((2,3),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a131202 a33685634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685634 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r198)))
  · exact Or.inl (branch_weaken a131202 a134348930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a131202 a537002114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002114 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a131202 a2147614850 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614850 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a131202 a8590065794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065794 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r198)))
  · exact Or.inl (branch_weaken a131202 a34359869570 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869570 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a131202 a137439084674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084674 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a131202 a549755945090 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a131106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false)}

def a131618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false)}

def a133154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,0),false)}

def a139298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false)}

def a163874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,0),false)}

theorem r441 : RobS (insert first (PHP 5 4)) 2 (↑a131106 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131106 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131106 a551911850090 (by decide +kernel) r163)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131106 a131106 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131106 a551911850090 ((0,1),false) (by decide +kernel) (by decide +kernel) r163)
  · exact Or.inl (branch_weaken a131106 a131106 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131106 a34494613670 ((0,3),false) (by decide +kernel) (by decide +kernel) r188)
  · exact Or.inl (branch_weaken a131106 a131618 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131618 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a131106 a133154 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133154 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a131106 a139298 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139298 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a131106 a163874 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163874 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a131106 a131106 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131106 a655394 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a655394 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a131106 a2228258 ((2,2),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a131106 a8519714 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519714 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a131106 a33685538 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685538 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a131106 a134348834 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348834 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a131106 a537002018 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002018 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a131106 a2147614754 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614754 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a131106 a8590065698 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065698 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a131106 a34359869474 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869474 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a131106 a137439084578 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084578 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a131106 a549755944994 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944994 a551911850090 (by decide +kernel) r163))

def a131082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false)}

def a131594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false)}

def a133130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false)}

def a139274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false)}

def a163850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false)}

theorem r442 : RobS (insert first (PHP 5 4)) 2 (↑a131082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131082 a551911850090 (by decide +kernel) r163)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131082 a131082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a131082 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a551911850090 ((0,2),false) (by decide +kernel) (by decide +kernel) r163)
  · exact Or.inl (branch_weaken a131082 a137978060954 ((0,3),false) (by decide +kernel) (by decide +kernel) r164)
  · exact Or.inl (branch_weaken a131082 a131594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a131082 a133130 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a133130 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a131082 a139274 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a131082 a163850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a131082 a131082 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131082 a655370 ((2,1),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a131082 a2228234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228234 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a131082 a8519690 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a131082 a33685514 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a131082 a134348810 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348810 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a131082 a537001994 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537001994 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a131082 a2147614730 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a131082 a8590065674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a131082 a34359869450 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869450 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a131082 a137439084554 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084554 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a131082 a549755944970 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944970 a551911850090 (by decide +kernel) r163))

def a34359771168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,1),false)}

def a34359771170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((4,1),false)}

def a34359771296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((4,1),false)}

def a34359771680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((4,1),false)}

def a34359773216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((4,1),false)}

def a34359779360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((4,1),false)}

def a34360295456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,1),false)}

def a34361868320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((4,1),false)}

def a34493988896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,1),false)}

def a34896642080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,2),false),((4,1),false)}

def a42949705760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,0),false),((4,1),false)}

def a584115585056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,1),false),((4,3),false)}

theorem r443 : RobS (insert first (PHP 5 4)) 2 (↑a34359771168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359771168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359771168 a34359771170 (by decide +kernel) (cube_mono a34359771170 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359771168 a34359771170 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771170 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359771168 a34359771176 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771176 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359771168 a34359771168 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771168 a34359771296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771296 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a34359771168 a34359771680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771680 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34359771168 a34359773216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359773216 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34359771168 a34359779360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359779360 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a34359771168 a34359771168 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771168 a34359902240 ((2,0),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a34359771168 a34360295456 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360295456 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a34359771168 a34361868320 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361868320 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34359771168 a34368159776 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368159776 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359771168 a34393325600 ((3,0),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a34359771168 a34493988896 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493988896 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a34359771168 a34896642080 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896642080 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34359771168 a36507254816 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507254816 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34359771168 a42949705760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705760 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359771168 a34359771168 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771168 a171798724640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798724640 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a34359771168 a584115585056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115585056 a586271457386 (by decide +kernel) r114))

def a8589967392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,0),false)}

def a8589967400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((4,0),false)}

def a8589967520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((4,0),false)}

def a8589967904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((4,0),false)}

def a8589969440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((4,0),false)}

def a8589975584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((4,0),false)}

def a8590098464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,0),false)}

def a8592064544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((4,0),false)}

def a8623521824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,0),false)}

def a9126838304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,2),false),((4,0),false)}

def a558345781280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,0),false),((4,3),false)}

theorem r444 : RobS (insert first (PHP 5 4)) 2 (↑a8589967392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589967392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589967392 a8589967394 (by decide +kernel) (cube_mono a8589967394 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589967392 a8589967394 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967394 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589967392 a8589967400 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967400 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589967392 a8589967392 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967392 a8589967520 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967520 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a8589967392 a8589967904 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967904 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a8589967392 a8589969440 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589969440 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a8589967392 a8589975584 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975584 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a8589967392 a8589967392 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967392 a8590098464 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098464 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a8589967392 a8590491680 ((2,1),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a8589967392 a8592064544 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592064544 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a8589967392 a8598356000 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598356000 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589967392 a8623521824 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521824 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a8589967392 a8724185120 ((3,1),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a8589967392 a9126838304 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126838304 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a8589967392 a10737451040 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451040 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8589967392 a8589967392 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967392 a42949705760 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705760 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967392 a146028920864 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920864 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a8589967392 a558345781280 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781280 a560501653610 (by decide +kernel) r115))

def a32928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false)}

def a33440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((1,3),false)}

def a34976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((1,3),false)}

def a164000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,0),false)}

def a557216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,1),false)}

def a33587360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,0),false)}

def a134250656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,1),false)}

theorem r445 : RobS (insert first (PHP 5 4)) 2 (↑a32928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32928 a34494515366 (by decide +kernel) r197)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32928 a34494515366 ((0,0),false) (by decide +kernel) (by decide +kernel) r197)
  · exact Or.inl (branch_weaken a32928 a8623653545 ((0,1),false) (by decide +kernel) (by decide +kernel) r198)
  · exact Or.inl (branch_weaken a32928 a32928 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32928 a32928 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32928 a33440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33440 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a32928 a34976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34976 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a32928 a41120 ((1,2),false) (by decide +kernel) (by decide +kernel) r66)
  · exact Or.inl (branch_weaken a32928 a32928 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32928 a164000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a164000 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a32928 a557216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557216 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a32928 a2130080 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130080 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a32928 a8421536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421536 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32928 a33587360 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587360 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a32928 a134250656 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250656 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a32928 a536903840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903840 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a32928 a2147516576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516576 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32928 a8589967520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967520 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a32928 a34359771296 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771296 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a32928 a137438986400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986400 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a32928 a549755846816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846816 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a32904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false)}

def a33416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,3),false)}

def a41096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((1,3),false)}

def a163976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false)}

def a2130056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false)}

def a33587336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,0),false)}

def a536903816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,2),false)}

def a8589967496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,0),false)}

def a137438986376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,2),false)}

theorem r446 : RobS (insert first (PHP 5 4)) 2 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32904 a137977962650 (by decide +kernel) r194)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32904 a137977962650 ((0,0),false) (by decide +kernel) (by decide +kernel) r194)
  · exact Or.inl (branch_weaken a32904 a32904 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a8623653545 ((0,2),false) (by decide +kernel) (by decide +kernel) r198)
  · exact Or.inl (branch_weaken a32904 a32904 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a33416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33416 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a32904 a34952 ((1,1),false) (by decide +kernel) (by decide +kernel) r67)
  · exact Or.inl (branch_weaken a32904 a41096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41096 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a32904 a32904 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a163976 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163976 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a32904 a557192 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557192 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a32904 a2130056 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130056 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a32904 a8421512 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421512 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a33587336 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a32904 a134250632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a32904 a536903816 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903816 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a32904 a2147516552 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516552 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a8589967496 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a32904 a34359771272 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771272 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a32904 a137438986376 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986376 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a32904 a549755846792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a32898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false)}

def a34946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((1,3),false)}

def a41090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((1,3),false)}

def a557186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false)}

def a2130050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,2),false)}

def a134250626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,1),false)}

def a536903810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,2),false)}

def a34359771266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,1),false)}

def a137438986370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,2),false)}

theorem r447 : RobS (insert first (PHP 5 4)) 2 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32898 a137977962650 (by decide +kernel) r194)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32898 a32898 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a137977962650 ((0,1),false) (by decide +kernel) (by decide +kernel) r194)
  · exact Or.inl (branch_weaken a32898 a34494515366 ((0,2),false) (by decide +kernel) (by decide +kernel) r197)
  · exact Or.inl (branch_weaken a32898 a32898 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a33410 ((1,0),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a32898 a34946 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34946 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a32898 a41090 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41090 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a32898 a32898 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a163970 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163970 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a557186 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557186 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a32898 a2130050 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130050 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a32898 a8421506 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421506 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a33587330 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a134250626 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a32898 a536903810 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903810 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a32898 a2147516546 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516546 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a8589967490 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a34359771266 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771266 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a32898 a137438986370 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986370 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a32898 a549755846786 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r447

end RUPResearch.KernelDominance6
