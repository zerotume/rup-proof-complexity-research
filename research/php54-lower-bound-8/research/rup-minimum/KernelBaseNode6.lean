import KernelBaseNode5

namespace RUPResearch.KernelBase

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r24 : RobS (PHP 5 4) 1 (↑u551911719530 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u551911719530) good551911719530) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u551911719530 u551911719530 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u551911719530 u551911719530 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u551911719530 u551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inr (branch_weaken u551911719530 u551911719530 ((0,3),true) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u551911719530 u551911719530 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u551911719530 u689889647210 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u689889647210) good689889647210))
  · exact Or.inl (branch_weaken u551911719530 u586406209130 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u689889647210 u586406209130 (by decide +kernel) (good_php (U := u689889647210) good689889647210)))
  · exact Or.inl (branch_weaken u551911719530 u551911719530 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u551911719530 u551911850602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911850602) good551911850602))
  · exact Or.inl (branch_weaken u551911719530 u551912243818 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551912243818) good551912243818))
  · exact Or.inl (branch_weaken u551911719530 u551913816682 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u551912243818 u551913816682 (by decide +kernel) (good_php (U := u551912243818) good551912243818)))
  · exact Or.inl (branch_weaken u551911719530 u551911719530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u551911719530 u551945273962 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u551911850602 u551945273962 (by decide +kernel) (good_php (U := u551911850602) good551911850602)))
  · exact Or.inl (branch_weaken u551911719530 u552045937258 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u551912243818 u552045937258 (by decide +kernel) (good_php (U := u551912243818) good551912243818)))
  · exact Or.inl (branch_weaken u551911719530 u552448590442 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p15 p9 u551912243818 u552448590442 (by decide +kernel) (good_php (U := u551912243818) good551912243818)))
  · exact Or.inl (branch_weaken u551911719530 u551911719530 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u551911719530 u560501654122 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u551911850602 u560501654122 (by decide +kernel) (good_php (U := u551911850602) good551911850602)))
  · exact Or.inl (branch_weaken u551911719530 u586271457898 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u551912243818 u586271457898 (by decide +kernel) (good_php (U := u551912243818) good551912243818)))
  · exact Or.inl (branch_weaken u551911719530 u689350673002 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p16 p9 u551912243818 u689350673002 (by decide +kernel) (good_php (U := u551912243818) good551912243818)))
  · exact Or.inl (branch_weaken u551911719530 u551911719530 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))

theorem r25 : RobS (PHP 5 4) 2 (↑u0 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r0 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u0 u2 ((0,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken u0 u8 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u2 u8 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u32 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p2 u2 u32 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u128 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p3 u2 u128 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u512 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u2 u512 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p4 p1 u2 u2048 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p4 p2 u2 u8192 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p3 u2 u32768 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u131072 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p5 u2 u131072 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u524288 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p6 p1 u2 u524288 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p6 p2 u2 u2097152 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p3 u2 u8388608 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p7 p5 u2 u33554432 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p7 p1 u2 u134217728 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p7 p2 u2 u536870912 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p7 p3 u2 u2147483648 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p8 p5 u2 u8589934592 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p8 p1 u2 u34359738368 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p8 p2 u2 u137438953472 (by decide +kernel) r1))
  · exact Or.inl (branch_weaken u0 u549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p8 p3 u2 u549755813888 (by decide +kernel) r1))

theorem r26 : RobS (PHP 5 4) 2 (↑u2 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r1 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2 u2 ((0,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken u2 u10 ((0,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken u2 u34 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u10 u34 (by decide +kernel) r2))
  · exact Or.inl (branch_weaken u2 u130 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u10 u130 (by decide +kernel) r2))
  · exact Or.inl (branch_weaken u2 u514 ((1,0),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken u2 u2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken u2 u8194 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u2050 u8194 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u32770 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u2050 u32770 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u131074 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u514 u131074 (by decide +kernel) r3))
  · exact Or.inl (branch_weaken u2 u524290 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u2050 u524290 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p9 u2050 u2097154 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p11 p10 u2050 u8388610 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u514 u33554434 (by decide +kernel) r3))
  · exact Or.inl (branch_weaken u2 u134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u2050 u134217730 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p12 p9 u2050 u536870914 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p12 p10 u2050 u2147483650 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u514 u8589934594 (by decide +kernel) r3))
  · exact Or.inl (branch_weaken u2 u34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u2050 u34359738370 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p13 p9 u2050 u137438953474 (by decide +kernel) r4))
  · exact Or.inl (branch_weaken u2 u549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p13 p10 u2050 u549755813890 (by decide +kernel) r4))

theorem r27 : RobS (PHP 5 4) 2 (↑u10 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r2 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u10 u10 ((0,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken u10 u10 ((0,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken u10 u551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken u10 u137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u551911719018 u137977929882 (by decide +kernel) r23))
  · exact Or.inl (branch_weaken u10 u522 ((1,0),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken u10 u2058 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u522 u2058 (by decide +kernel) r5))
  · exact Or.inl (branch_weaken u10 u8202 ((1,2),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken u10 u32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u8202 u32778 (by decide +kernel) r6))
  · exact Or.inl (branch_weaken u10 u131082 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u522 u131082 (by decide +kernel) r5))
  · exact Or.inl (branch_weaken u10 u524298 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p11 p1 u522 u524298 (by decide +kernel) r5))
  · exact Or.inl (branch_weaken u10 u2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u8202 u2097162 (by decide +kernel) r6))
  · exact Or.inl (branch_weaken u10 u8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p11 p14 u8202 u8388618 (by decide +kernel) r6))
  · exact Or.inl (branch_weaken u10 u33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u522 u33554442 (by decide +kernel) r5))
  · exact Or.inl (branch_weaken u10 u134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p12 p1 u522 u134217738 (by decide +kernel) r5))
  · exact Or.inl (branch_weaken u10 u536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u8202 u536870922 (by decide +kernel) r6))
  · exact Or.inl (branch_weaken u10 u2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p12 p14 u8202 u2147483658 (by decide +kernel) r6))
  · exact Or.inl (branch_weaken u10 u8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u522 u8589934602 (by decide +kernel) r5))
  · exact Or.inl (branch_weaken u10 u34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p13 p1 u522 u34359738378 (by decide +kernel) r5))
  · exact Or.inl (branch_weaken u10 u137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u8202 u137438953482 (by decide +kernel) r6))
  · exact Or.inl (branch_weaken u10 u549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p13 p14 u8202 u549755813898 (by decide +kernel) r6))

end RUPResearch.KernelBase
