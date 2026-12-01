import KernelDominance9Data

namespace RUPResearch.KernelDominance9

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a168427520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168427522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168427528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168427552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168427648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168428032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168429568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168435712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168460288 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a8758362112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a34528165888 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137607380992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549924241408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,3),false)}

def a688983285920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

theorem r0 : RobS (insert first (PHP 5 4)) 1 (↑a168427520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a168427520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a168427520 a168427522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427522) ((2,3),false) ((3,2),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u133642 a168427522 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a168427520 a168427522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427522) ((2,3),false) ((3,2),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u133642 a168427522 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427528 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427528) ((2,3),false) ((3,2),false) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u133642 a168427528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427552) ((2,3),false) ((3,2),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u2099722 a168427552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427648) ((2,3),false) ((3,2),false) (good_php_transport p5_23014 p4_0132 RUPResearch.KernelBase.u2099722 a168427648 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168428032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168428032) ((2,3),false) ((3,2),false) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u133642 a168428032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168429568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168429568) ((2,3),false) ((3,2),false) (good_php_transport p5_23104 p4_1023 RUPResearch.KernelBase.u133642 a168429568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168435712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168435712) ((2,3),false) ((3,2),false) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u2099722 a168435712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168460288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168460288) ((2,3),false) ((3,2),false) (good_php_transport p5_23104 p4_0132 RUPResearch.KernelBase.u2099722 a168460288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427520 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a168427520 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a168427520 a688983285920 ((2,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((2,3),false) ((2,3),false) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a688983285920 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((2,3),false) ((2,3),false) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a168427520 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a688983285920 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((2,3),false) ((2,3),false) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a168427520 a688983285920 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((2,3),false) ((2,3),false) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a8758362112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362112) ((2,3),false) ((3,2),false) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u133642 a8758362112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a34528165888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34528165888) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u133642 a34528165888 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a137607380992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137607380992) ((2,3),false) ((3,2),false) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u2099722 a137607380992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a549924241408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549924241408) ((2,3),false) ((3,2),false) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u2099722 a549924241408 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a2621480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false)}

def a2621992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,1),false),((2,2),false)}

def a2623528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((2,2),false)}

def a2629672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,1),false),((2,2),false)}

def a2654248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false),((2,2),false)}

def a36175912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,0),false)}

def a136839208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a539492392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,2),false)}

def a2150105128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,3),false)}

def a8592556072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,0),false)}

def a34362359848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,1),false)}

def a137441574952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,2),false)}

def a549758435368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,3),false)}

def a560533766825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560537895530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r1 : RobS (insert first (PHP 5 4)) 1 (↑a2621480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2621480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621480 a560537895530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((2,3),false) ((2,3),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621480 a560537895530 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((2,3),false) ((2,3),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a2621480 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a560533766825 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2621992) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u2099722 a2621992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2623528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2623528) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u133642 a2623528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2629672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2629672) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_2103 RUPResearch.KernelBase.u133642 a2629672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2654248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2654248) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_1230 RUPResearch.KernelBase.u2099722 a2654248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a560533766825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621480 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a2621480 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a560537895530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((2,3),false) ((2,3),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a36175912 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36175912) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u2099722 a36175912 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a136839208 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136839208) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u133642 a136839208 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a539492392 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539492392) ((3,2),false) ((3,2),false) (good_php_transport p5_02314 p4_2103 RUPResearch.KernelBase.u133642 a539492392 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2150105128 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2150105128) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u2099722 a2150105128 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a8592556072 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592556072) ((2,3),false) ((3,2),false) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u2099722 a8592556072 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a34362359848 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34362359848) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u133642 a34362359848 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a137441574952 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441574952) ((2,3),false) ((3,2),false) (good_php_transport p5_02413 p4_2103 RUPResearch.KernelBase.u133642 a137441574952 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a549758435368 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758435368) ((2,3),false) ((3,2),false) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u2099722 a549758435368 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a655370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false)}

def a655882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,1),false)}

def a657418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),false)}

def a663562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false),((2,1),false)}

def a688138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false),((2,1),false)}

def a34209802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a134873098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a537526282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,2),false)}

def a2148139018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,3),false)}

def a8590589962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a34360393738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,1),false)}

def a137439608842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,2),false)}

def a549756469258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,3),false)}

def a689886109850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689889255530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r2 : RobS (insert first (PHP 5 4)) 1 (↑a655370 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a655370 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655370 a689889255530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889255530) ((2,3),false) ((2,3),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u689889647210 a689889255530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655370 a655370 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a655370 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a689889255530 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889255530) ((2,3),false) ((2,3),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u689889647210 a689889255530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a689886109850 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a655882 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655882) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u133642 a655882 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a657418 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a657418) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_1023 RUPResearch.KernelBase.u133642 a657418 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a663562 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663562) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2099722 a663562 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a688138 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688138) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_0132 RUPResearch.KernelBase.u2099722 a688138 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a655370 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a655370 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a689886109850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a689889255530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889255530) ((2,3),false) ((2,3),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u689889647210 a689889255530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a34209802 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34209802) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u133642 a34209802 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a134873098 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134873098) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u133642 a134873098 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a537526282 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537526282) ((3,2),false) ((3,2),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u2099722 a537526282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a2148139018 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2148139018) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u2099722 a2148139018 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a8590589962 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590589962) ((2,3),false) ((3,2),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u133642 a8590589962 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a34360393738 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34360393738) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u133642 a34360393738 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a137439608842 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439608842) ((2,3),false) ((3,2),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2099722 a137439608842 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a549756469258 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756469258) ((2,3),false) ((3,2),false) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u2099722 a549756469258 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a139586568200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586570248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586576392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586600968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139587092488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139588665352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false),((4,2),false)}

def a139594956808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620122632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720785928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a140123439112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176502792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946306568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,1),false),((4,2),false)}

def a689342382088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r3 : RobS (insert first (PHP 5 4)) 1 (↑a139586568200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586568200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586568200 a139586568202 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568202) ((2,3),false) ((3,2),false) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u2149581322 a139586568202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586568200 a139586568202 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568202) ((2,3),false) ((3,2),false) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u2149581322 a139586568202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a139586568232 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568232) ((2,3),false) ((3,2),false) (good_php_transport p5_04231 p4_2103 RUPResearch.KernelBase.u2149581322 a139586568232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568328 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568328) ((2,3),false) ((3,2),false) (good_php_transport p5_03241 p4_3102 RUPResearch.KernelBase.u2149581322 a139586568328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568712 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568712) ((2,3),false) ((3,2),false) (good_php_transport p5_12043 p4_0123 RUPResearch.KernelBase.u550293209602 a139586568712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586570248 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586570248) ((2,3),false) ((3,2),false) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u550293209602 a139586570248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586576392 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586576392) ((2,3),false) ((3,2),false) (good_php_transport p5_14203 p4_2013 RUPResearch.KernelBase.u550293209602 a139586576392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586600968 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586600968) ((2,3),false) ((3,2),false) (good_php_transport p5_13204 p4_3012 RUPResearch.KernelBase.u550293209602 a139586600968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a139587092488 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139587092488) ((2,3),false) ((3,2),false) (good_php_transport p5_20431 p4_1023 RUPResearch.KernelBase.u2149581322 a139587092488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139588665352 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588665352) ((2,3),false) ((3,2),false) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u2149581322 a139588665352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139594956808 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594956808) ((2,3),false) ((2,3),false) (good_php_transport p5_23041 p4_3012 RUPResearch.KernelBase.u2149581322 a139594956808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139620122632 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620122632) ((2,3),false) ((3,2),false) (good_php_transport p5_32041 p4_0312 RUPResearch.KernelBase.u2149581322 a139620122632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139720785928 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720785928) ((2,3),false) ((3,2),false) (good_php_transport p5_30241 p4_1302 RUPResearch.KernelBase.u2149581322 a139720785928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a140123439112 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123439112) ((3,2),false) ((3,2),false) (good_php_transport p5_34201 p4_2301 RUPResearch.KernelBase.u2149581322 a140123439112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a148176502792 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176502792) ((2,3),false) ((3,2),false) (good_php_transport p5_42031 p4_0213 RUPResearch.KernelBase.u2149581322 a148176502792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a173946306568 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946306568) ((4,1),false) ((4,1),false) (good_php_transport p5_40231 p4_1203 RUPResearch.KernelBase.u2149581322 a173946306568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a689342382088 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342382088) ((2,3),false) ((3,2),false) (good_php_transport p5_43201 p4_3201 RUPResearch.KernelBase.u2149581322 a689342382088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a10739515400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739517448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739523592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739548168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739646472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10740039688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10747904008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,3),false),((4,0),false)}

def a10773069832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10873733128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a11276386312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((3,3),false),((4,0),false)}

def a45099253768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148178468872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a560495329288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r4 : RobS (insert first (PHP 5 4)) 1 (↑a10739515400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10739515400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10739515400 a10739515402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515402) ((2,3),false) ((3,2),false) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u2149581322 a10739515402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10739515400 a10739515402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515402) ((2,3),false) ((3,2),false) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u2149581322 a10739515402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10739515432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515432) ((2,3),false) ((3,2),false) (good_php_transport p5_02431 p4_2103 RUPResearch.KernelBase.u2149581322 a10739515432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515528 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515528) ((2,3),false) ((3,2),false) (good_php_transport p5_03421 p4_3102 RUPResearch.KernelBase.u2149581322 a10739515528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515912) ((2,3),false) ((3,2),false) (good_php_transport p5_14023 p4_0123 RUPResearch.KernelBase.u550293209602 a10739515912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739517448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739517448) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u550293209602 a10739517448 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739523592 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739523592) ((2,3),false) ((3,2),false) (good_php_transport p5_12403 p4_2013 RUPResearch.KernelBase.u550293209602 a10739523592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739548168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739548168) ((2,3),false) ((3,2),false) (good_php_transport p5_13402 p4_3012 RUPResearch.KernelBase.u550293209602 a10739548168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739646472 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739646472) ((2,3),false) ((3,2),false) (good_php_transport p5_24031 p4_0213 RUPResearch.KernelBase.u2149581322 a10739646472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10740039688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10740039688) ((2,3),false) ((3,2),false) (good_php_transport p5_20431 p4_1203 RUPResearch.KernelBase.u2149581322 a10740039688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10747904008 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10747904008) ((2,3),false) ((2,3),false) (good_php_transport p5_23401 p4_3201 RUPResearch.KernelBase.u2149581322 a10747904008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10773069832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10773069832) ((2,3),false) ((3,2),false) (good_php_transport p5_34021 p4_0312 RUPResearch.KernelBase.u2149581322 a10773069832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10873733128 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10873733128) ((2,3),false) ((3,2),false) (good_php_transport p5_30421 p4_1302 RUPResearch.KernelBase.u2149581322 a10873733128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a11276386312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11276386312) ((3,2),false) ((3,2),false) (good_php_transport p5_32401 p4_2301 RUPResearch.KernelBase.u2149581322 a11276386312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a45099253768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45099253768) ((4,1),false) ((4,1),false) (good_php_transport p5_40231 p4_1023 RUPResearch.KernelBase.u2149581322 a45099253768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a148178468872 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148178468872) ((2,3),false) ((3,2),false) (good_php_transport p5_42031 p4_2013 RUPResearch.KernelBase.u2149581322 a148178468872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a560495329288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560495329288) ((2,3),false) ((3,2),false) (good_php_transport p5_43021 p4_3012 RUPResearch.KernelBase.u2149581322 a560495329288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a139586961410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586963458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586969602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586994178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139587092482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139589058562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a139595350018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620515842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a139721179138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a140123832322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176896002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946699778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a689342775298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r5 : RobS (insert first (PHP 5 4)) 1 (↑a139586961410 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586961410 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586961410 a139586961418 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961418) ((2,3),false) ((3,2),false) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u2149581322 a139586961418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a139586961418 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961418) ((2,3),false) ((3,2),false) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u2149581322 a139586961418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961442 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961442) ((2,3),false) ((3,2),false) (good_php_transport p5_04231 p4_2013 RUPResearch.KernelBase.u2149581322 a139586961442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961538 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961538) ((2,3),false) ((3,2),false) (good_php_transport p5_03241 p4_3012 RUPResearch.KernelBase.u2149581322 a139586961538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961922 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961922) ((2,3),false) ((3,2),false) (good_php_transport p5_01243 p4_0123 RUPResearch.KernelBase.u550293209602 a139586961922 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586963458 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586963458) ((2,3),false) ((3,2),false) (good_php_transport p5_12043 p4_1023 RUPResearch.KernelBase.u550293209602 a139586963458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586969602 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586969602) ((2,3),false) ((3,2),false) (good_php_transport p5_14023 p4_2013 RUPResearch.KernelBase.u550293209602 a139586969602 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586994178 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586994178) ((2,3),false) ((3,2),false) (good_php_transport p5_13024 p4_3012 RUPResearch.KernelBase.u550293209602 a139586994178 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139587092482 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139587092482) ((2,3),false) ((3,2),false) (good_php_transport p5_20431 p4_0123 RUPResearch.KernelBase.u2149581322 a139587092482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a139589058562 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139589058562) ((2,3),false) ((3,2),false) (good_php_transport p5_24031 p4_2103 RUPResearch.KernelBase.u2149581322 a139589058562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139595350018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139595350018) ((2,3),false) ((2,3),false) (good_php_transport p5_23041 p4_3102 RUPResearch.KernelBase.u2149581322 a139595350018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139620515842 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620515842) ((2,3),false) ((3,2),false) (good_php_transport p5_30241 p4_0312 RUPResearch.KernelBase.u2149581322 a139620515842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139721179138 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139721179138) ((2,3),false) ((3,2),false) (good_php_transport p5_32041 p4_1302 RUPResearch.KernelBase.u2149581322 a139721179138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a140123832322 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123832322) ((3,2),false) ((3,2),false) (good_php_transport p5_34021 p4_2301 RUPResearch.KernelBase.u2149581322 a140123832322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a148176896002 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176896002) ((2,3),false) ((3,2),false) (good_php_transport p5_40231 p4_0213 RUPResearch.KernelBase.u2149581322 a148176896002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a173946699778 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946699778) ((4,1),false) ((4,1),false) (good_php_transport p5_42031 p4_1203 RUPResearch.KernelBase.u2149581322 a173946699778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a689342775298 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342775298) ((2,3),false) ((3,2),false) (good_php_transport p5_43021 p4_3201 RUPResearch.KernelBase.u2149581322 a689342775298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a2147622920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147622922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147622952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147623048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147623432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147624968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147655688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((3,3),false)}

def a2148147208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,1),false),((3,3),false)}

def a2149720072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,2),false),((3,3),false)}

def a2156011528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false),((3,3),false)}

def a2181177352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false),((3,3),false)}

def a2281840648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,1),false),((3,3),false)}

def a2684493832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,2),false),((3,3),false)}

def a10737557512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,0),false)}

def a36507361288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a551903436808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,3),false)}

theorem r6 : RobS (insert first (PHP 5 4)) 1 (↑a2147622920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2147622920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147622920 a2147622922 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622922) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2149581322 a2147622922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147622920 a2147622922 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622922) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2149581322 a2147622922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2147622952 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622952) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u2149581322 a2147622952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147623048 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147623048) ((2,3),false) ((3,2),false) (good_php_transport p5_03214 p4_3102 RUPResearch.KernelBase.u2149581322 a2147623048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147623432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147623432) ((2,3),false) ((3,2),false) (good_php_transport p5_12034 p4_0213 RUPResearch.KernelBase.u2149581322 a2147623432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147624968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147624968) ((2,3),false) ((3,2),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u2149581322 a2147624968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2147655688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147655688) ((2,3),false) ((3,2),false) (good_php_transport p5_13204 p4_3201 RUPResearch.KernelBase.u2149581322 a2147655688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2148147208 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2148147208) ((2,3),false) ((3,2),false) (good_php_transport p5_20134 p4_1023 RUPResearch.KernelBase.u2149581322 a2148147208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2149720072 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149720072) ((2,3),false) ((3,2),false) (good_php_transport p5_21034 p4_2013 RUPResearch.KernelBase.u2149581322 a2149720072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2156011528 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156011528) ((2,3),false) ((2,3),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u2149581322 a2156011528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2181177352 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181177352) ((2,3),false) ((3,2),false) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u2149581322 a2181177352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2281840648 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281840648) ((2,3),false) ((3,2),false) (good_php_transport p5_30214 p4_1302 RUPResearch.KernelBase.u2149581322 a2281840648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2684493832 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684493832) ((3,2),false) ((3,2),false) (good_php_transport p5_31204 p4_2301 RUPResearch.KernelBase.u2149581322 a2684493832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a10737557512 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737557512) ((2,3),false) ((3,2),false) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u550293209602 a10737557512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a36507361288 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507361288) ((4,1),false) ((4,1),false) (good_php_transport p5_04213 p4_1023 RUPResearch.KernelBase.u550293209602 a36507361288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a139586576392 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586576392) ((2,3),false) ((3,2),false) (good_php_transport p5_14203 p4_2013 RUPResearch.KernelBase.u550293209602 a139586576392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a551903436808 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551903436808) ((2,3),false) ((3,2),false) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u550293209602 a551903436808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a2149582850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149582858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149582882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149582978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149583362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149591042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false),((3,3),false)}

def a2149615618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false),((3,3),false)}

def a2149713922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false),((3,3),false)}

def a2150107138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false),((3,3),false)}

def a2157971458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((3,3),false)}

def a2183137282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false),((3,3),false)}

def a2283800578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a2686453762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a10739517442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a36509321218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a139588536322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a551905396738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,3),false)}

theorem r7 : RobS (insert first (PHP 5 4)) 1 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2149582850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149582850 a2149582858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582858) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149582858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582858) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u2149581322 a2149582858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582882) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_2013 RUPResearch.KernelBase.u2149581322 a2149582882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149582978) ((2,3),false) ((3,2),false) (good_php_transport p5_03124 p4_3012 RUPResearch.KernelBase.u2149581322 a2149582978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149583362 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149583362) ((2,3),false) ((3,2),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u2149581322 a2149583362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2149591042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149591042) ((2,3),false) ((3,2),false) (good_php_transport p5_12034 p4_2103 RUPResearch.KernelBase.u2149581322 a2149591042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149615618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149615618) ((2,3),false) ((3,2),false) (good_php_transport p5_13024 p4_3102 RUPResearch.KernelBase.u2149581322 a2149615618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149713922 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149713922) ((2,3),false) ((3,2),false) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u2149581322 a2149713922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2150107138 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2150107138) ((2,3),false) ((3,2),false) (good_php_transport p5_21034 p4_1203 RUPResearch.KernelBase.u2149581322 a2150107138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a2157971458 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2157971458) ((2,3),false) ((2,3),false) (good_php_transport p5_23014 p4_3201 RUPResearch.KernelBase.u2149581322 a2157971458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2183137282 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183137282) ((2,3),false) ((3,2),false) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u2149581322 a2183137282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2283800578 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2283800578) ((2,3),false) ((3,2),false) (good_php_transport p5_31024 p4_1302 RUPResearch.KernelBase.u2149581322 a2283800578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2686453762 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2686453762) ((3,2),false) ((3,2),false) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u2149581322 a2686453762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a2149582850 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149582850 a10739517442 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739517442) ((2,3),false) ((3,2),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u550293209602 a10739517442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a36509321218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509321218) ((4,1),false) ((4,1),false) (good_php_transport p5_14023 p4_1023 RUPResearch.KernelBase.u550293209602 a36509321218 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a139588536322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588536322) ((2,3),false) ((3,2),false) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u550293209602 a139588536322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2149582850 a551905396738 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551905396738) ((2,3),false) ((3,2),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a10280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false)}

def a141352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false)}

def a534568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false)}

def a2107432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,2),false)}

def a8398888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,3),false)}

def a33564712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((3,0),false)}

def a134228008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((3,1),false)}

def a536881192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((3,2),false)}

def a2147493928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((3,3),false)}

def a8589944872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((4,0),false)}

def a34359748648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((4,1),false)}

def a137438963752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((4,2),false)}

def a549755824168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((4,3),false)}

def a560535333545 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560535349610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r8 : RobS (insert first (PHP 5 4)) 1 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10280 a560535349610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((2,3),false) ((2,3),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10280 a560535349610 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((2,3),false) ((2,3),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535333545 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((2,3),false) ((2,3),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a560535333545 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((2,3),false) ((2,3),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a10280 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a10280 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10280 a560535349610 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((2,3),false) ((2,3),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a141352 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a141352) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u2099722 a141352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a534568 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a534568) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u133642 a534568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2107432 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2107432) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u133642 a2107432 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8398888 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8398888) ((2,3),false) ((2,3),false) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u2099722 a8398888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a33564712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33564712) ((2,3),false) ((3,2),false) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u2099722 a33564712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a134228008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134228008) ((2,3),false) ((3,2),false) (good_php_transport p5_01324 p4_1203 RUPResearch.KernelBase.u133642 a134228008 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a536881192 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536881192) ((3,2),false) ((3,2),false) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u133642 a536881192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a2147493928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147493928) ((2,3),false) ((3,2),false) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u2099722 a2147493928 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a8589944872 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589944872) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u2099722 a8589944872 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a34359748648 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359748648) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u133642 a34359748648 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a137438963752 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438963752) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_2103 RUPResearch.KernelBase.u133642 a137438963752 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10280 a549755824168 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755824168) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u2099722 a549755824168 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a2570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false)}

def a133642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false)}

def a526858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false)}

def a2099722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,2),false)}

def a8391178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,3),false)}

def a33557002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((3,0),false)}

def a134220298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((3,1),false)}

def a536873482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((3,2),false)}

def a2147486218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((3,3),false)}

def a8589937162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((4,0),false)}

def a34359740938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((4,1),false)}

def a137438956042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((4,2),false)}

def a549755816458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((4,3),false)}

def a689889634970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689889647210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r9 : RobS (insert first (PHP 5 4)) 1 (↑a2570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2570 a689889647210 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((2,3),false) ((2,3),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2570 a2570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a2570 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a689889647210 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((2,3),false) ((2,3),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a689889634970 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((2,3),false) ((2,3),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2570 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a2570 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2570 a689889634970 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889634970) ((2,3),false) ((2,3),false) (good_php_transport p5_10234 p4_0123 RUPResearch.KernelBase.u689889647210 a689889634970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a689889647210 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((2,3),false) ((2,3),false) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a133642 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a133642) ((2,3),false) ((3,2),false) RUPResearch.KernelBase.good133642 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a526858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a526858) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u133642 a526858 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2099722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2099722) ((2,3),false) ((3,2),false) RUPResearch.KernelBase.good2099722 (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a8391178 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8391178) ((2,3),false) ((2,3),false) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u2099722 a8391178 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a33557002 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a33557002) ((2,3),false) ((3,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u133642 a33557002 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a134220298 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134220298) ((2,3),false) ((3,2),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u133642 a134220298 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a536873482 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a536873482) ((3,2),false) ((3,2),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u2099722 a536873482 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a2147486218 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147486218) ((2,3),false) ((3,2),false) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u2099722 a2147486218 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a8589937162 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8589937162) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u133642 a8589937162 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a34359740938 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34359740938) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u133642 a34359740938 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a137438956042 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137438956042) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u2099722 a137438956042 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2570 a549755816458 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755816458) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u2099722 a549755816458 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a549789376520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789376648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789377032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789378568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789409288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false),((4,3),false)}

def a549789507592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false),((4,3),false)}

def a549789900808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549791473672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549797765128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a549923594248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550326247432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a551936860168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a558379311112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a584149114888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false),((4,3),false)}

def a687228329992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r10 : RobS (insert first (PHP 5 4)) 1 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549789376520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789376520 a549789376522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((2,3),false) ((3,2),false) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789376520 a549789376522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376522) ((2,3),false) ((3,2),false) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u2149581322 a549789376522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789376552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376552) ((2,3),false) ((3,2),false) (good_php_transport p5_01342 p4_2103 RUPResearch.KernelBase.u2149581322 a549789376552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789376648) ((2,3),false) ((3,2),false) (good_php_transport p5_04312 p4_3102 RUPResearch.KernelBase.u2149581322 a549789376648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789377032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789377032) ((2,3),false) ((3,2),false) (good_php_transport p5_13042 p4_0213 RUPResearch.KernelBase.u2149581322 a549789377032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789378568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789378568) ((2,3),false) ((3,2),false) (good_php_transport p5_10342 p4_1203 RUPResearch.KernelBase.u2149581322 a549789378568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549789409288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789409288) ((2,3),false) ((3,2),false) (good_php_transport p5_14302 p4_3201 RUPResearch.KernelBase.u2149581322 a549789409288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789507592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789507592) ((2,3),false) ((3,2),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u550293209602 a549789507592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789900808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900808) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u550293209602 a549789900808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549791473672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791473672) ((2,3),false) ((3,2),false) (good_php_transport p5_12304 p4_2013 RUPResearch.KernelBase.u550293209602 a549791473672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549797765128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((2,3),false) ((2,3),false) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789376520 a549923594248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923594248) ((2,3),false) ((3,2),false) (good_php_transport p5_30142 p4_1023 RUPResearch.KernelBase.u2149581322 a549923594248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a550326247432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326247432) ((3,2),false) ((3,2),false) (good_php_transport p5_31042 p4_2013 RUPResearch.KernelBase.u2149581322 a550326247432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a551936860168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551936860168) ((2,3),false) ((3,2),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u2149581322 a551936860168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a558379311112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379311112) ((2,3),false) ((3,2),false) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u2149581322 a558379311112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a584149114888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149114888) ((4,1),false) ((4,1),false) (good_php_transport p5_40312 p4_1302 RUPResearch.KernelBase.u2149581322 a584149114888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a687228329992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228329992) ((2,3),false) ((3,2),false) (good_php_transport p5_41302 p4_2301 RUPResearch.KernelBase.u2149581322 a687228329992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789376520 a549789376520 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549757913090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757921282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757945858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758044162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false),((4,3),false)}

def a549758437378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false),((4,3),false)}

def a549766301698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((4,3),false)}

def a549791467522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549892130818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a550294784002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a558347847682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false),((4,3),false)}

def a584117651458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false),((4,3),false)}

def a687196866562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false),((4,3),false)}

theorem r11 : RobS (insert first (PHP 5 4)) 1 (↑a549757913090 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549757913090 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757913090 a549757913098 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913098) ((2,3),false) ((3,2),false) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u2149581322 a549757913098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549757913098 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913098) ((2,3),false) ((3,2),false) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u2149581322 a549757913098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913122 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913122) ((2,3),false) ((3,2),false) (good_php_transport p5_02143 p4_2013 RUPResearch.KernelBase.u2149581322 a549757913122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913218 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913218) ((2,3),false) ((3,2),false) (good_php_transport p5_04123 p4_3012 RUPResearch.KernelBase.u2149581322 a549757913218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913602 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913602) ((2,3),false) ((3,2),false) (good_php_transport p5_10243 p4_0123 RUPResearch.KernelBase.u2149581322 a549757913602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549757921282 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757921282) ((2,3),false) ((3,2),false) (good_php_transport p5_12043 p4_2103 RUPResearch.KernelBase.u2149581322 a549757921282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757945858 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757945858) ((2,3),false) ((3,2),false) (good_php_transport p5_14023 p4_3102 RUPResearch.KernelBase.u2149581322 a549757945858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549758044162 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758044162) ((2,3),false) ((3,2),false) (good_php_transport p5_20143 p4_0213 RUPResearch.KernelBase.u2149581322 a549758044162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549758437378 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758437378) ((2,3),false) ((3,2),false) (good_php_transport p5_21043 p4_1203 RUPResearch.KernelBase.u2149581322 a549758437378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549766301698 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549766301698) ((2,3),false) ((2,3),false) (good_php_transport p5_24013 p4_3201 RUPResearch.KernelBase.u2149581322 a549766301698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549791467522 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791467522) ((2,3),false) ((3,2),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u550293209602 a549791467522 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549892130818 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892130818) ((2,3),false) ((3,2),false) (good_php_transport p5_13024 p4_1023 RUPResearch.KernelBase.u550293209602 a549892130818 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a550294784002 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294784002) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u550293209602 a550294784002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a551905396738 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551905396738) ((2,3),false) ((3,2),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a558347847682 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347847682) ((2,3),false) ((3,2),false) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u2149581322 a558347847682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a584117651458 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584117651458) ((4,1),false) ((4,1),false) (good_php_transport p5_41023 p4_1302 RUPResearch.KernelBase.u2149581322 a584117651458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a687196866562 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687196866562) ((2,3),false) ((3,2),false) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u2149581322 a687196866562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a552044494976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552044494978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552044494984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552044495008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552044495488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552044497024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552044503168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a560634429568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560651207298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),true),((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a561188078210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a586404233344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689483448448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r12 : RobS (insert first (PHP 5 4)) 1 (↑a552044494976 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a552044494976 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552044494976 a552044494978 (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044494978) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_0123 RUPResearch.KernelBase.u551912243818 a552044494978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552044494976 a552044494978 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044494978) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_0123 RUPResearch.KernelBase.u551912243818 a552044494978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044494984 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044494984) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_1023 RUPResearch.KernelBase.u551911850602 a552044494984 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044495008 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044495008) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u551912243818 a552044495008 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044494976 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552044494976 a552044495488 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044495488) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_0123 RUPResearch.KernelBase.u551912243818 a552044495488 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044497024 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044497024) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_1023 RUPResearch.KernelBase.u551911850602 a552044497024 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044503168 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044503168) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_1203 RUPResearch.KernelBase.u551912243818 a552044503168 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044494976 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552044494976 a552044494976 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552044494976 a552044494976 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552044494976 a552044494976 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552044494976 a552044494976 ((2,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552044494976 a560651207298 ((3,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560651207298) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_0213 u561055433322 a560651207298 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044494976 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552044494976 a561188078210 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561188078210) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u689889647210 a561188078210 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044494976 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552044494976 a560634429568 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560634429568) ((3,2),false) ((4,1),false) (good_php_transport p5_24301 p4_0123 RUPResearch.KernelBase.u551912243818 a560634429568 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a586404233344 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586404233344) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u551911850602 a586404233344 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a689483448448 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689483448448) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_1203 RUPResearch.KernelBase.u551912243818 a689483448448 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552044494976 a552044494976 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551943831680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551943831682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551943831688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551943831712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551943832192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551943833728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551943839872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a560533766272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a586303570048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586370680968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,1),true),((3,3),false),((4,1),false),((4,3),false)}

def a586907551880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a689382785152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r13 : RobS (insert first (PHP 5 4)) 1 (↑a551943831680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551943831680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551943831680 a551943831682 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943831682) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_0123 RUPResearch.KernelBase.u551911850602 a551943831682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551943831680 a551943831682 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943831682) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_0123 RUPResearch.KernelBase.u551911850602 a551943831682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a551943831688 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943831688) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u551912243818 a551943831688 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a551943831712 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943831712) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u551912243818 a551943831712 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a551943831680 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551943831680 a551943832192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943832192) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_0123 RUPResearch.KernelBase.u551911850602 a551943832192 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a551943833728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943833728) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u551912243818 a551943833728 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a551943839872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943839872) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_0213 RUPResearch.KernelBase.u551912243818 a551943839872 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a551943831680 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551943831680 a551943831680 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551943831680 a551943831680 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551943831680 a551943831680 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551943831680 a551943831680 ((2,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551943831680 a551943831680 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551943831680 a586370680968 ((3,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586370680968) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_1203 u561055433322 a586370680968 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a586907551880 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586907551880) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u689889647210 a586907551880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a551943831680 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551943831680 a560533766272 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766272) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u551911850602 a560533766272 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a586303570048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586303570048) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u551912243818 a586303570048 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a689382785152 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689382785152) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_0213 RUPResearch.KernelBase.u551912243818 a689382785152 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551943831680 a551943831680 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551910277256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910277768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910279304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910285448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a552447148168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,3),false)}

def a560500211848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,0),false),((4,3),false)}

def a586270015624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,1),false),((4,3),false)}

def a689349230728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r14 : RobS (insert first (PHP 5 4)) 1 (↑a551910277256 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551910277256 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551910277256 a689886109850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551910277256 a689886109850 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a551910277256 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277256 a560533766825 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a551910277256 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277256 a551910277768 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551910277768) ((3,2),false) ((4,1),false) (good_php_transport p5_21034 p4_0123 RUPResearch.KernelBase.u551912243818 a551910277768 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a551910279304 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551910279304) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_1023 RUPResearch.KernelBase.u551911850602 a551910279304 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a551910285448 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551910285448) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u551912243818 a551910285448 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a551910277256 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277256 a551910277256 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277256 a551910277256 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277256 a551910277256 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551910277256 a551910277256 ((2,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277256 a551943831688 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943831688) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u551912243818 a551943831688 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a552044494984 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044494984) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_1023 RUPResearch.KernelBase.u551911850602 a552044494984 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a552447148168 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552447148168) ((3,2),false) ((3,2),false) (good_php_transport p5_20314 p4_1203 RUPResearch.KernelBase.u551912243818 a552447148168 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a551910277256 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277256 a560500211848 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560500211848) ((3,2),false) ((4,1),false) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u551912243818 a560500211848 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a586270015624 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586270015624) ((4,1),false) ((4,1),false) (good_php_transport p5_20413 p4_1023 RUPResearch.KernelBase.u551911850602 a586270015624 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a689349230728 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689349230728) ((3,2),false) ((4,1),false) (good_php_transport p5_20413 p4_1203 RUPResearch.KernelBase.u551912243818 a689349230728 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277256 a551910277256 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8624145065 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624147113 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624153257 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624177833 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8758362793 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a9161015977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a10771628713 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a42983883433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a146063098537 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146609414825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a558379958953 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

theorem r15 : RobS (insert first (PHP 5 4)) 1 (↑a8624145065 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8624145065 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8624145065 a8624147113 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8624145065 a8624145065 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624147113 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624153257 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624153257) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_1230 RUPResearch.KernelBase.u551912243818 a8624153257 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624177833 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624177833) ((2,3),false) ((3,2),false) (good_php_transport p5_02134 p4_1320 RUPResearch.KernelBase.u551912243818 a8624177833 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a560533766825 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a146609414825 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((2,3),false) ((2,3),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8758362793 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362793) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u551911850602 a8758362793 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a9161015977 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9161015977) ((3,2),false) ((3,2),false) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u551912243818 a9161015977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a10771628713 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771628713) ((2,3),false) ((3,2),false) (good_php_transport p5_02314 p4_1320 RUPResearch.KernelBase.u551912243818 a10771628713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a42983883433 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983883433) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u551911850602 a42983883433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a146063098537 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146063098537) ((2,3),false) ((3,2),false) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u551912243818 a146063098537 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a558379958953 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379958953) ((2,3),false) ((3,2),false) (good_php_transport p5_02413 p4_1320 RUPResearch.KernelBase.u551912243818 a558379958953 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

#print axioms r15

end RUPResearch.KernelDominance9
