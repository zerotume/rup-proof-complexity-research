import KernelBaseNode0

namespace RUPResearch.KernelBase

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r4 : RobS (PHP 5 4) 1 (↑u2050 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u2050) good2050) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2050 u2050 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2050) good2050))
  · exact Or.inl (branch_weaken u2050 u2058 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u522 u2058 (by decide +kernel) (good_php (U := u522) good522)))
  · exact Or.inl (branch_weaken u2050 u2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u8202 u2082 (by decide +kernel) (good_php (U := u8202) good8202)))
  · exact Or.inl (branch_weaken u2050 u2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u8202 u2178 (by decide +kernel) (good_php (U := u8202) good8202)))
  · exact Or.inl (branch_weaken u2050 u2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u522 u2562 (by decide +kernel) (good_php (U := u522) good522)))
  · exact Or.inl (branch_weaken u2050 u2050 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2050) good2050))
  · exact Or.inl (branch_weaken u2050 u10242 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p4 p17 u8202 u10242 (by decide +kernel) (good_php (U := u8202) good8202)))
  · exact Or.inl (branch_weaken u2050 u34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p18 u8202 u34818 (by decide +kernel) (good_php (U := u8202) good8202)))
  · exact Or.inl (branch_weaken u2050 u133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u524802 u133122 (by decide +kernel) (good_php (U := u524802) good524802)))
  · exact Or.inl (branch_weaken u2050 u526338 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p19 p1 u524802 u526338 (by decide +kernel) (good_php (U := u524802) good524802)))
  · exact Or.inl (branch_weaken u2050 u2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2099202) good2099202))
  · exact Or.inl (branch_weaken u2050 u8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u2099202 u8390658 (by decide +kernel) (good_php (U := u2099202) good2099202)))
  · exact Or.inl (branch_weaken u2050 u33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u524802 u33556482 (by decide +kernel) (good_php (U := u524802) good524802)))
  · exact Or.inl (branch_weaken u2050 u134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p20 p1 u524802 u134219778 (by decide +kernel) (good_php (U := u524802) good524802)))
  · exact Or.inl (branch_weaken u2050 u536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u2099202 u536872962 (by decide +kernel) (good_php (U := u2099202) good2099202)))
  · exact Or.inl (branch_weaken u2050 u2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p15 p14 u2099202 u2147485698 (by decide +kernel) (good_php (U := u2099202) good2099202)))
  · exact Or.inl (branch_weaken u2050 u8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u524802 u8589936642 (by decide +kernel) (good_php (U := u524802) good524802)))
  · exact Or.inl (branch_weaken u2050 u34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p21 p1 u524802 u34359740418 (by decide +kernel) (good_php (U := u524802) good524802)))
  · exact Or.inl (branch_weaken u2050 u137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u2099202 u137438955522 (by decide +kernel) (good_php (U := u2099202) good2099202)))
  · exact Or.inl (branch_weaken u2050 u549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p16 p14 u2099202 u549755815938 (by decide +kernel) (good_php (U := u2099202) good2099202)))

theorem r5 : RobS (PHP 5 4) 1 (↑u522 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u522) good522) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u522 u522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u522) good522))
  · exact Or.inl (branch_weaken u522 u522 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u522) good522))
  · exact Or.inl (branch_weaken u522 u551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u522 u137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u551911719530 u137977930394 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u522 u522 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u522) good522))
  · exact Or.inl (branch_weaken u522 u2570 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2570) good2570))
  · exact Or.inl (branch_weaken u522 u8714 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u8714) good8714))
  · exact Or.inl (branch_weaken u522 u33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u8714 u33290 (by decide +kernel) (good_php (U := u8714) good8714)))
  · exact Or.inl (branch_weaken u522 u131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u131594) good131594))
  · exact Or.inl (branch_weaken u522 u524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u524810) good524810))
  · exact Or.inl (branch_weaken u522 u2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2097674) good2097674))
  · exact Or.inl (branch_weaken u522 u8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u2097674 u8389130 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u522 u33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u131594 u33554954 (by decide +kernel) (good_php (U := u131594) good131594)))
  · exact Or.inl (branch_weaken u522 u134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u524810 u134218250 (by decide +kernel) (good_php (U := u524810) good524810)))
  · exact Or.inl (branch_weaken u522 u536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u2097674 u536871434 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u522 u2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p15 p14 u2097674 u2147484170 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u522 u8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u131594 u8589935114 (by decide +kernel) (good_php (U := u131594) good131594)))
  · exact Or.inl (branch_weaken u522 u34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u524810 u34359738890 (by decide +kernel) (good_php (U := u524810) good524810)))
  · exact Or.inl (branch_weaken u522 u137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u2097674 u137438953994 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u522 u549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p16 p14 u2097674 u549755814410 (by decide +kernel) (good_php (U := u2097674) good2097674)))

theorem r6 : RobS (PHP 5 4) 1 (↑u8202 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u8202) good8202) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u8202 u8202 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u8202) good8202))
  · exact Or.inl (branch_weaken u8202 u8202 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u8202) good8202))
  · exact Or.inl (branch_weaken u8202 u551911727210 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p2 u551911719530 u551911727210 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u8202 u137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u551911719018 u137977929882 (by decide +kernel) (good_php (U := u551911719018) good551911719018)))
  · exact Or.inl (branch_weaken u8202 u8714 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u8714) good8714))
  · exact Or.inl (branch_weaken u8202 u10250 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u8714 u10250 (by decide +kernel) (good_php (U := u8714) good8714)))
  · exact Or.inl (branch_weaken u8202 u8202 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u8202) good8202))
  · exact Or.inl (branch_weaken u8202 u40970 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u40970) good40970))
  · exact Or.inl (branch_weaken u8202 u139274 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u2097674 u139274 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u8202 u532490 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p11 p1 u2097674 u532490 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u8202 u2105354 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2105354) good2105354))
  · exact Or.inl (branch_weaken u8202 u8396810 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u8396810) good8396810))
  · exact Or.inl (branch_weaken u8202 u33562634 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u2097674 u33562634 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u8202 u134225930 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p12 p1 u2097674 u134225930 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u8202 u536879114 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u2105354 u536879114 (by decide +kernel) (good_php (U := u2105354) good2105354)))
  · exact Or.inl (branch_weaken u8202 u2147491850 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u8396810 u2147491850 (by decide +kernel) (good_php (U := u8396810) good8396810)))
  · exact Or.inl (branch_weaken u8202 u8589942794 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u2097674 u8589942794 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u8202 u34359746570 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p13 p1 u2097674 u34359746570 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u8202 u137438961674 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u2105354 u137438961674 (by decide +kernel) (good_php (U := u2105354) good2105354)))
  · exact Or.inl (branch_weaken u8202 u549755822090 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u8396810 u549755822090 (by decide +kernel) (good_php (U := u8396810) good8396810)))

theorem r7 : RobS (PHP 5 4) 1 (↑u2570 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u2570) good2570) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2570 u2570 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2570) good2570))
  · exact Or.inl (branch_weaken u2570 u2570 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2570) good2570))
  · exact Or.inl (branch_weaken u2570 u689889647210 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u689889647210) good689889647210))
  · exact Or.inl (branch_weaken u2570 u689889634970 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u689889647210 u689889634970 (by decide +kernel) (good_php (U := u689889647210) good689889647210)))
  · exact Or.inl (branch_weaken u2570 u2570 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2570) good2570))
  · exact Or.inl (branch_weaken u2570 u2570 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2570) good2570))
  · exact Or.inl (branch_weaken u2570 u689889634970 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u689889647210 u689889634970 (by decide +kernel) (good_php (U := u689889647210) good689889647210)))
  · exact Or.inl (branch_weaken u2570 u689889647210 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u689889647210) good689889647210))
  · exact Or.inl (branch_weaken u2570 u133642 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u133642) good133642))
  · exact Or.inl (branch_weaken u2570 u526858 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u133642 u526858 (by decide +kernel) (good_php (U := u133642) good133642)))
  · exact Or.inl (branch_weaken u2570 u2099722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2099722) good2099722))
  · exact Or.inl (branch_weaken u2570 u8391178 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u2099722 u8391178 (by decide +kernel) (good_php (U := u2099722) good2099722)))
  · exact Or.inl (branch_weaken u2570 u33557002 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u133642 u33557002 (by decide +kernel) (good_php (U := u133642) good133642)))
  · exact Or.inl (branch_weaken u2570 u134220298 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p15 p1 u133642 u134220298 (by decide +kernel) (good_php (U := u133642) good133642)))
  · exact Or.inl (branch_weaken u2570 u536873482 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u2099722 u536873482 (by decide +kernel) (good_php (U := u2099722) good2099722)))
  · exact Or.inl (branch_weaken u2570 u2147486218 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p15 p14 u2099722 u2147486218 (by decide +kernel) (good_php (U := u2099722) good2099722)))
  · exact Or.inl (branch_weaken u2570 u8589937162 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u133642 u8589937162 (by decide +kernel) (good_php (U := u133642) good133642)))
  · exact Or.inl (branch_weaken u2570 u34359740938 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p16 p1 u133642 u34359740938 (by decide +kernel) (good_php (U := u133642) good133642)))
  · exact Or.inl (branch_weaken u2570 u137438956042 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u2099722 u137438956042 (by decide +kernel) (good_php (U := u2099722) good2099722)))
  · exact Or.inl (branch_weaken u2570 u549755816458 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p16 p14 u2099722 u549755816458 (by decide +kernel) (good_php (U := u2099722) good2099722)))

end RUPResearch.KernelBase
