import KernelBaseNode9

namespace RUPResearch.KernelBase

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r40 : RobS (PHP 5 4) 3 (↑u2050 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r29 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2050 u2050 ((0,0),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken u2050 u2058 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u522 u2058 (by decide +kernel) r30))
  · exact Or.inl (branch_weaken u2050 u2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u8202 u2082 (by decide +kernel) r31))
  · exact Or.inl (branch_weaken u2050 u2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u8202 u2178 (by decide +kernel) r31))
  · exact Or.inl (branch_weaken u2050 u2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u522 u2562 (by decide +kernel) r30))
  · exact Or.inl (branch_weaken u2050 u2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken u2050 u10242 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p4 p17 u8202 u10242 (by decide +kernel) r31))
  · exact Or.inl (branch_weaken u2050 u34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p18 u8202 u34818 (by decide +kernel) r31))
  · exact Or.inl (branch_weaken u2050 u133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u524802 u133122 (by decide +kernel) r33))
  · exact Or.inl (branch_weaken u2050 u526338 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p19 p1 u524802 u526338 (by decide +kernel) r33))
  · exact Or.inl (branch_weaken u2050 u2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken u2050 u8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u2099202 u8390658 (by decide +kernel) r34))
  · exact Or.inl (branch_weaken u2050 u33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u524802 u33556482 (by decide +kernel) r33))
  · exact Or.inl (branch_weaken u2050 u134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p20 p1 u524802 u134219778 (by decide +kernel) r33))
  · exact Or.inl (branch_weaken u2050 u536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u2099202 u536872962 (by decide +kernel) r34))
  · exact Or.inl (branch_weaken u2050 u2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p15 p14 u2099202 u2147485698 (by decide +kernel) r34))
  · exact Or.inl (branch_weaken u2050 u8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u524802 u8589936642 (by decide +kernel) r33))
  · exact Or.inl (branch_weaken u2050 u34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p21 p1 u524802 u34359740418 (by decide +kernel) r33))
  · exact Or.inl (branch_weaken u2050 u137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u2099202 u137438955522 (by decide +kernel) r34))
  · exact Or.inl (branch_weaken u2050 u549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p16 p14 u2099202 u549755815938 (by decide +kernel) r34))

theorem r41 : RobS (PHP 5 4) 4 (↑u0 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r36 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u0 u2 ((0,0),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken u0 u8 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u2 u8 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u32 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p2 u2 u32 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u128 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p3 u2 u128 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u512 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u2 u512 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p4 p1 u2 u2048 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p4 p2 u2 u8192 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p3 u2 u32768 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u131072 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p5 u2 u131072 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u524288 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p6 p1 u2 u524288 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p6 p2 u2 u2097152 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p3 u2 u8388608 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p7 p5 u2 u33554432 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p7 p1 u2 u134217728 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p7 p2 u2 u536870912 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p7 p3 u2 u2147483648 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p8 p5 u2 u8589934592 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p8 p1 u2 u34359738368 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p8 p2 u2 u137438953472 (by decide +kernel) r37))
  · exact Or.inl (branch_weaken u0 u549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p8 p3 u2 u549755813888 (by decide +kernel) r37))

theorem r42 : RobS (PHP 5 4) 4 (↑u2 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r37 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2 u2 ((0,0),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken u2 u10 ((0,1),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken u2 u34 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u10 u34 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken u2 u130 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u10 u130 (by decide +kernel) r38))
  · exact Or.inl (branch_weaken u2 u514 ((1,0),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken u2 u2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken u2 u8194 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u2050 u8194 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u32770 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u2050 u32770 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u131074 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u514 u131074 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken u2 u524290 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u2050 u524290 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p9 u2050 u2097154 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p11 p10 u2050 u8388610 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u514 u33554434 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken u2 u134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u2050 u134217730 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p12 p9 u2050 u536870914 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p12 p10 u2050 u2147483650 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u514 u8589934594 (by decide +kernel) r39))
  · exact Or.inl (branch_weaken u2 u34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u2050 u34359738370 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p13 p9 u2050 u137438953474 (by decide +kernel) r40))
  · exact Or.inl (branch_weaken u2 u549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p13 p10 u2050 u549755813890 (by decide +kernel) r40))

theorem r43 : RobS (PHP 5 4) 5 (↑u0 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r41 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u0 u2 ((0,0),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken u0 u8 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u2 u8 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u32 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p2 u2 u32 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u128 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p3 u2 u128 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u512 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u2 u512 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p4 p1 u2 u2048 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p4 p2 u2 u8192 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p3 u2 u32768 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u131072 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p5 u2 u131072 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u524288 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p6 p1 u2 u524288 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p6 p2 u2 u2097152 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p3 u2 u8388608 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p7 p5 u2 u33554432 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p7 p1 u2 u134217728 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p7 p2 u2 u536870912 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p7 p3 u2 u2147483648 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p8 p5 u2 u8589934592 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p8 p1 u2 u34359738368 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p8 p2 u2 u137438953472 (by decide +kernel) r42))
  · exact Or.inl (branch_weaken u0 u549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p8 p3 u2 u549755813888 (by decide +kernel) r42))

end RUPResearch.KernelBase
