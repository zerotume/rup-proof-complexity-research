import KernelDominance7Node5

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a586808328298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586808328810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586808330346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586808336490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586808459370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586808852586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586810425450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586875963498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a655529910378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r96 : RobS (insert first (PHP 5 4)) 1 (↑a586808328298 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a586808328298 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a586808328298 a586808328810 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808328810) ((4,1),false) ((4,1),false) (good_php_transport p5_12304 p4_0132 u174392877090 a586808328810 (by decide +kernel) good174392877090) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a586808328298 a586808328298 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586808328298 a586808328810 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808328810) ((4,1),false) ((4,1),false) (good_php_transport p5_12304 p4_0132 u174392877090 a586808328810 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586808330346 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808330346) ((4,1),false) ((4,1),false) (good_php_transport p5_12403 p4_0231 u174392877216 a586808330346 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586808336490 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808336490) ((4,1),false) ((4,1),false) (good_php_transport p5_12304 p4_0132 u174392877216 a586808336490 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586808328298 a586808459370 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808459370) ((4,1),false) ((4,1),false) (good_php_transport p5_21304 p4_0132 u174392877090 a586808459370 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586808852586 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808852586) ((4,1),false) ((4,1),false) (good_php_transport p5_21403 p4_0231 u174392877216 a586808852586 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586810425450 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586810425450) ((4,1),false) ((4,1),false) (good_php_transport p5_21304 p4_0132 u174392877216 a586810425450 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586808328298 a586909517930 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586909517930) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u689889647210 a586909517930 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a586808328298 a586875963498 ((3,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586875963498) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_1023 u561055433322 a586875963498 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586808328298 a664119844970 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a586808328298 a655529910378 ((4,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655529910378) ((4,1),false) ((4,1),false) (good_php_transport p5_01243 p4_2013 u561055433322 a655529910378 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586808328298 a586808328298 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8590491680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590491682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590491688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590491808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590492192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590493728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590499872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,1),false),((4,0),false)}

def a8590622752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a8592588832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,2),false),((4,0),false)}

def a8598880288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,3),false),((4,0),false)}

def a9127362592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a42950230048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,0),false),((4,1),false)}

def a146029445152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,0),false),((4,2),false)}

def a558346305568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,0),false),((4,3),false)}

theorem r97 : RobS (insert first (PHP 5 4)) 1 (↑a8590491680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8590491680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590491680 a8590491682 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590491682) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u2149581322 a8590491682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590491680 a8590491682 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590491682) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u2149581322 a8590491682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491688 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590491688) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u2149581322 a8590491688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491680 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590491680 a8590491808 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590491808) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3201 RUPResearch.KernelBase.u2149581322 a8590491808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590492192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590492192) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_0312 RUPResearch.KernelBase.u2149581322 a8590492192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590493728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590493728) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_1302 RUPResearch.KernelBase.u2149581322 a8590493728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590499872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590499872) ((2,3),true) ((3,2),true) (good_php_transport p5_10423 p4_2301 RUPResearch.KernelBase.u2149581322 a8590499872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491680 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590491680 a8590622752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590622752) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u2149581322 a8590622752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491680 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590491680 a8592588832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592588832) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_2103 RUPResearch.KernelBase.u2149581322 a8592588832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8598880288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598880288) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_3102 RUPResearch.KernelBase.u2149581322 a8598880288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8624046112 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624046112) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u550293209602 a8624046112 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8724709408 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724709408) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u550293209602 a8724709408 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a9127362592 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127362592) ((2,3),true) ((3,3),true) (good_php_transport p5_03421 p4_2013 RUPResearch.KernelBase.u550293209602 a9127362592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a10737975328 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737975328) ((2,3),true) ((3,2),true) (good_php_transport p5_13420 p4_3012 RUPResearch.KernelBase.u550293209602 a10737975328 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a8590491680 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590491680 a42950230048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950230048) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_1023 RUPResearch.KernelBase.u2149581322 a42950230048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a146029445152 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029445152) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_2013 RUPResearch.KernelBase.u2149581322 a146029445152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590491680 a558346305568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558346305568) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_3012 RUPResearch.KernelBase.u2149581322 a558346305568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a8592064520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592064648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592065032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592066568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592072712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592195592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592588808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,2),false),((4,0),false)}

def a8600453128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((2,3),false),((4,0),false)}

def a8726282248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a42951802888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,1),false)}

def a146031017992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,2),false)}

def a558347878408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false),((4,3),false)}

theorem r98 : RobS (insert first (PHP 5 4)) 1 (↑a8592064520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8592064520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592064520 a8592064522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064522) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u2149581322 a8592064522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592064520 a8592064522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064522) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u2149581322 a8592064522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8592064552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064552) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2103 RUPResearch.KernelBase.u2149581322 a8592064552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592064648) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3102 RUPResearch.KernelBase.u2149581322 a8592064648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592065032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592065032) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_0312 RUPResearch.KernelBase.u2149581322 a8592065032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592066568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592066568) ((2,3),true) ((3,2),true) (good_php_transport p5_10423 p4_1302 RUPResearch.KernelBase.u2149581322 a8592066568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592072712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592072712) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_2301 RUPResearch.KernelBase.u2149581322 a8592072712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8592195592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592195592) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u2149581322 a8592195592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592588808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592588808) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_1203 RUPResearch.KernelBase.u2149581322 a8592588808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a8600453128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8600453128) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_3201 RUPResearch.KernelBase.u2149581322 a8600453128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8625618952 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625618952) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_0123 RUPResearch.KernelBase.u550293209602 a8625618952 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8726282248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726282248) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_1023 RUPResearch.KernelBase.u550293209602 a8726282248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a9128935432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9128935432) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2013 RUPResearch.KernelBase.u550293209602 a9128935432 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a10739548168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739548168) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_3012 RUPResearch.KernelBase.u550293209602 a10739548168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a8592064520 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592064520 a42951802888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42951802888) ((4,1),false) ((4,1),false) (good_php_transport p5_40213 p4_1023 RUPResearch.KernelBase.u2149581322 a42951802888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a146031017992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031017992) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_2013 RUPResearch.KernelBase.u2149581322 a146031017992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8592064520 a558347878408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347878408) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_3012 RUPResearch.KernelBase.u2149581322 a558347878408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a8598331400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598331402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598331432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598331528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598331912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598333448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598364168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,3),false),((4,0),false)}

def a8598462472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598855688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,3),false),((4,0),false)}

def a8600428552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((2,3),false),((4,0),false)}

def a8732549128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a42958069768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false),((4,1),false)}

def a146037284872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false),((4,2),false)}

def a558354145288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,0),false),((4,3),false)}

theorem r99 : RobS (insert first (PHP 5 4)) 1 (↑a8598331400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8598331400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598331400 a8598331402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331402) ((3,2),true) ((3,3),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u2149581322 a8598331402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598331400 a8598331402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331402) ((3,2),true) ((3,3),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u2149581322 a8598331402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331400 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598331400 a8598331432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331432) ((3,2),true) ((3,3),true) (good_php_transport p5_01423 p4_2103 RUPResearch.KernelBase.u2149581322 a8598331432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331528 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331528) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3102 RUPResearch.KernelBase.u2149581322 a8598331528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598331912) ((3,2),true) ((3,3),true) (good_php_transport p5_14023 p4_0213 RUPResearch.KernelBase.u2149581322 a8598331912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598333448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598333448) ((3,2),true) ((3,3),true) (good_php_transport p5_10423 p4_1203 RUPResearch.KernelBase.u2149581322 a8598333448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331400 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598331400 a8598364168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598364168) ((3,2),true) ((3,3),true) (good_php_transport p5_12403 p4_3201 RUPResearch.KernelBase.u2149581322 a8598364168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598462472 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598462472) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u2149581322 a8598462472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598855688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598855688) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1302 RUPResearch.KernelBase.u2149581322 a8598855688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8600428552 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8600428552) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_2301 RUPResearch.KernelBase.u2149581322 a8600428552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331400 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598331400 a8631885832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8631885832) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u550293209602 a8631885832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8732549128 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732549128) ((3,2),true) ((3,3),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u550293209602 a8732549128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a9135202312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135202312) ((3,3),true) ((4,1),false) (good_php_transport p5_13402 p4_2013 RUPResearch.KernelBase.u550293209602 a9135202312 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a10745815048 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10745815048) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_3012 RUPResearch.KernelBase.u550293209602 a10745815048 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a8598331400 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598331400 a42958069768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42958069768) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_1023 RUPResearch.KernelBase.u2149581322 a42958069768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a146037284872 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146037284872) ((3,2),true) ((3,3),true) (good_php_transport p5_41023 p4_2013 RUPResearch.KernelBase.u2149581322 a146037284872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8598331400 a558354145288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354145288) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_3012 RUPResearch.KernelBase.u2149581322 a558354145288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137439117320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439119368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439125512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439641608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a137441214472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((4,2),false)}

def a137447505928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,3),false),((4,2),false)}

def a137573335048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a146029051912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,0),false),((4,2),false)}

def a171798855688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,1),false),((4,2),false)}

def a687194931208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,2),false),((4,3),false)}

theorem r100 : RobS (insert first (PHP 5 4)) 1 (↑a137439117320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137439117320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439117320 a137439117322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117322) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439117322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439117320 a137439117322 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117322) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439117322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439117352 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117352) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2103 RUPResearch.KernelBase.u2149581322 a137439117352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117448 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117448) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_3102 RUPResearch.KernelBase.u2149581322 a137439117448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117832 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117832) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_0312 RUPResearch.KernelBase.u2149581322 a137439117832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439119368 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439119368) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_1302 RUPResearch.KernelBase.u2149581322 a137439119368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439125512 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439125512) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_2301 RUPResearch.KernelBase.u2149581322 a137439125512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439641608 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439641608) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439641608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137441214472 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441214472) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u2149581322 a137441214472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137447505928 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447505928) ((3,2),true) ((3,3),true) (good_php_transport p5_21043 p4_3012 RUPResearch.KernelBase.u2149581322 a137447505928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137472671752 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472671752) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_0123 RUPResearch.KernelBase.u550293209602 a137472671752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137573335048 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335048) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1023 RUPResearch.KernelBase.u550293209602 a137573335048 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137975988232 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137975988232) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u550293209602 a137975988232 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a139586600968 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586600968) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_3012 RUPResearch.KernelBase.u550293209602 a139586600968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a146029051912 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029051912) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u2149581322 a146029051912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a171798855688 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798855688) ((4,1),false) ((4,1),false) (good_php_transport p5_40213 p4_1203 RUPResearch.KernelBase.u2149581322 a171798855688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a687194931208 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194931208) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_3201 RUPResearch.KernelBase.u2149581322 a687194931208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549755953160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755953162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755953192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755953288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755953672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755955208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755985928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((4,3),false)}

def a549756477448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,1),false),((4,3),false)}

def a549758050312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,2),false),((4,3),false)}

def a549764341768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false),((4,3),false)}

def a549890170888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a558345887752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,0),false),((4,3),false)}

def a584115691528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,1),false),((4,3),false)}

def a687194906632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,2),false),((4,3),false)}

theorem r101 : RobS (insert first (PHP 5 4)) 1 (↑a549755953160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549755953160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755953160 a549755953162 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953162) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_0123 RUPResearch.KernelBase.u2149581322 a549755953162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755953160 a549755953162 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953162) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_0123 RUPResearch.KernelBase.u2149581322 a549755953162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953160 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755953160 a549755953192 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953192) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_2103 RUPResearch.KernelBase.u2149581322 a549755953192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953288 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953288) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_3102 RUPResearch.KernelBase.u2149581322 a549755953288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953672 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755953672) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_0213 RUPResearch.KernelBase.u2149581322 a549755953672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755955208 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755955208) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_1203 RUPResearch.KernelBase.u2149581322 a549755955208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953160 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755953160 a549755985928 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549755985928) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_3201 RUPResearch.KernelBase.u2149581322 a549755985928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953160 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755953160 a549756477448 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756477448) ((2,3),true) ((3,2),true) (good_php_transport p5_20143 p4_1023 RUPResearch.KernelBase.u2149581322 a549756477448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549758050312 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758050312) ((2,3),true) ((3,2),true) (good_php_transport p5_21043 p4_2013 RUPResearch.KernelBase.u2149581322 a549758050312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549764341768 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764341768) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u2149581322 a549764341768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549789507592 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789507592) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u550293209602 a549789507592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549890170888 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890170888) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1023 RUPResearch.KernelBase.u550293209602 a549890170888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a550292824072 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292824072) ((2,3),true) ((3,3),true) (good_php_transport p5_13204 p4_2013 RUPResearch.KernelBase.u550293209602 a550292824072 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a551903436808 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551903436808) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u550293209602 a551903436808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a558345887752 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345887752) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u2149581322 a558345887752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a584115691528 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584115691528) ((4,1),false) ((4,1),false) (good_php_transport p5_40213 p4_1302 RUPResearch.KernelBase.u2149581322 a584115691528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a687194906632 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194906632) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_2301 RUPResearch.KernelBase.u2149581322 a687194906632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549755953160 a549755953160 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439510530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439511042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439512578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439518722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439641602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a137441607682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false),((4,2),false)}

def a137447899138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,3),false),((4,2),false)}

def a137473064962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a146029445122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,0),false),((4,2),false)}

def a171799248898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,1),false),((4,2),false)}

def a687195324418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r102 : RobS (insert first (PHP 5 4)) 1 (↑a137439510530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137439510530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439510530 a137439510538 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510538) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439510538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137439510538 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510538) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439510538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510562 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510562) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2013 RUPResearch.KernelBase.u2149581322 a137439510562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510658 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510658) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_3012 RUPResearch.KernelBase.u2149581322 a137439510658 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439511042 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439511042) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_0312 RUPResearch.KernelBase.u2149581322 a137439511042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439512578 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439512578) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_1302 RUPResearch.KernelBase.u2149581322 a137439512578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439518722 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439518722) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_2301 RUPResearch.KernelBase.u2149581322 a137439518722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137439641602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439641602) ((2,3),true) ((3,2),true) (good_php_transport p5_20413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439641602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137441607682 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441607682) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_2103 RUPResearch.KernelBase.u2149581322 a137441607682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137447899138 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447899138) ((3,2),true) ((3,3),true) (good_php_transport p5_21043 p4_3102 RUPResearch.KernelBase.u2149581322 a137447899138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137473064962 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473064962) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u550293209602 a137473064962 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137573728258 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573728258) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u550293209602 a137573728258 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137976381442 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137976381442) ((2,3),true) ((3,3),true) (good_php_transport p5_34021 p4_2013 RUPResearch.KernelBase.u550293209602 a137976381442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a139586994178 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586994178) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_3012 RUPResearch.KernelBase.u550293209602 a139586994178 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a146029445122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029445122) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0213 RUPResearch.KernelBase.u2149581322 a146029445122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a171799248898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171799248898) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_1203 RUPResearch.KernelBase.u2149581322 a171799248898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a687195324418 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687195324418) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_3201 RUPResearch.KernelBase.u2149581322 a687195324418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549756346370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756346378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756346402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756346498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756346882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756348418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756379138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false),((4,3),false)}

def a549756477442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,1),false),((4,3),false)}

def a549758443522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,2),false),((4,3),false)}

def a549764734978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,3),false),((4,3),false)}

def a549789900802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a558346280962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,0),false),((4,3),false)}

def a584116084738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,1),false),((4,3),false)}

def a687195299842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r103 : RobS (insert first (PHP 5 4)) 1 (↑a549756346370 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549756346370 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756346370 a549756346378 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346378) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_1023 RUPResearch.KernelBase.u2149581322 a549756346378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756346370 a549756346370 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756346370 a549756346378 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346378) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_1023 RUPResearch.KernelBase.u2149581322 a549756346378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346402 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346402) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_2013 RUPResearch.KernelBase.u2149581322 a549756346402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346498 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346498) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_3012 RUPResearch.KernelBase.u2149581322 a549756346498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346882 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756346882) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_0213 RUPResearch.KernelBase.u2149581322 a549756346882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756348418 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756348418) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_1203 RUPResearch.KernelBase.u2149581322 a549756348418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346370 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756346370 a549756379138 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756379138) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_3201 RUPResearch.KernelBase.u2149581322 a549756379138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756477442 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756477442) ((2,3),true) ((3,2),true) (good_php_transport p5_20143 p4_0123 RUPResearch.KernelBase.u2149581322 a549756477442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346370 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756346370 a549758443522 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758443522) ((2,3),true) ((3,2),true) (good_php_transport p5_21043 p4_2103 RUPResearch.KernelBase.u2149581322 a549758443522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549764734978 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764734978) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_3102 RUPResearch.KernelBase.u2149581322 a549764734978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549789900802 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900802) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u550293209602 a549789900802 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549890564098 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890564098) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u550293209602 a549890564098 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a550293217282 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293217282) ((2,3),true) ((3,3),true) (good_php_transport p5_13024 p4_2013 RUPResearch.KernelBase.u550293209602 a550293217282 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a551903830018 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551903830018) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_3012 RUPResearch.KernelBase.u550293209602 a551903830018 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a558346280962 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558346280962) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0312 RUPResearch.KernelBase.u2149581322 a558346280962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a584116084738 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584116084738) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u2149581322 a584116084738 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a687195299842 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687195299842) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_2301 RUPResearch.KernelBase.u2149581322 a687195299842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549756346370 a549756346370 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a687733743770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733744282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733745818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733776538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733874842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687734268058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687742132378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687767298202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687867961498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a689881227418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a726422135450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r104 : RobS (insert first (PHP 5 4)) 1 (↑a687733743770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a687733743770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687733743770 a687733744282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a687733743770 a687733743770 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733744282 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733745818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733745818) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u551912243818 a687733745818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733776538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733776538) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u551911850602 a687733776538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733874842 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733874842) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u551912243818 a687733874842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687734268058 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687734268058) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u551912243818 a687734268058 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687742132378 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687742132378) ((3,3),true) ((4,1),false) (good_php_transport p5_02413 p4_3012 RUPResearch.KernelBase.u551911850602 a687742132378 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687767298202 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687767298202) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u551912243818 a687767298202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687867961498 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687867961498) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u551912243818 a687867961498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a689881227418 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689881227418) ((2,3),true) ((4,1),false) (good_php_transport p5_03412 p4_3012 RUPResearch.KernelBase.u551911850602 a689881227418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a713638291610 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a726422135450 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687733743770 a687733743770 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146567864474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567864986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567866522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567897242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567995546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146568388762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146576253082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146601418906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146702082202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a148715348122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a457961414810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r105 : RobS (insert first (PHP 5 4)) 1 (↑a146567864474 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146567864474 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146567864474 a146567864986 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a146567864474 a146567864474 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567864986 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567866522 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567866522) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u551912243818 a146567866522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146567897242 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567897242) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u551912243818 a146567897242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567995546 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567995546) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u551911850602 a146567995546 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146568388762 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146568388762) ((2,3),true) ((3,3),true) (good_php_transport p5_04213 p4_0132 RUPResearch.KernelBase.u551912243818 a146568388762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a146576253082 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146576253082) ((3,3),true) ((4,1),false) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u551912243818 a146576253082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146601418906 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601418906) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u551911850602 a146601418906 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146702082202 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146702082202) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0132 RUPResearch.KernelBase.u551912243818 a146702082202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a148715348122 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148715348122) ((2,3),true) ((4,1),false) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u551912243818 a148715348122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a457961414810 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961414810) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u689889647210 a457961414810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146567864474 a146567864474 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146567864474 a713638291610 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a713099315336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099315848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099323528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099348104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r106 : RobS (insert first (PHP 5 4)) 1 (↑a713099315336 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a713099315336 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a713099315336 a713638291610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a713099315336 a713638291610 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713099315336 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315336 a713133001385 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713099315336 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315336 a713099315848 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099315848) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_0321 RUPResearch.KernelBase.u551912243818 a713099315848 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713099315336 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315336 a713099323528 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099323528) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_2301 RUPResearch.KernelBase.u551912243818 a713099323528 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713099348104 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099348104) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_3021 RUPResearch.KernelBase.u551911850602 a713099348104 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713099446408 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099446408) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0321 RUPResearch.KernelBase.u551912243818 a713099446408 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713099315336 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315336 a713101412488 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101412488) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u551912243818 a713101412488 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713107703944 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107703944) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_3021 RUPResearch.KernelBase.u551911850602 a713107703944 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713132869768 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713132869768) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_0321 RUPResearch.KernelBase.u551912243818 a713132869768 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713099315336 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315336 a713636186248 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713636186248) ((2,3),true) ((3,3),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u551912243818 a713636186248 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a715246798984 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715246798984) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_3021 RUPResearch.KernelBase.u551911850602 a715246798984 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315336 a713099315336 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a713099315336 a713099315336 ((4,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315336 a713099315336 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315336 a713099315336 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a11425415810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425424002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45785154178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r107 : RobS (insert first (PHP 5 4)) 1 (↑a11425415810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11425415810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415810 a148866474650 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a148866474650 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a45785680550 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425417858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425417858) ((2,3),true) ((4,1),false) (good_php_transport p5_31024 p4_1320 RUPResearch.KernelBase.u551912243818 a11425417858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425424002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425424002) ((2,3),true) ((4,1),false) (good_php_transport p5_31024 p4_2310 RUPResearch.KernelBase.u551912243818 a11425424002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425448578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425448578) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_3120 RUPResearch.KernelBase.u551911850602 a11425448578 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425940098 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425940098) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_1320 RUPResearch.KernelBase.u551912243818 a11425940098 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a11427512962 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512962) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_2310 RUPResearch.KernelBase.u551912243818 a11427512962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a45793542786 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542786) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_2103 u174392877216 a45793542786 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11425415810 a11425415810 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a11425415810 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415810 a45785154178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154178) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_1320 RUPResearch.KernelBase.u551912243818 a45785154178 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a148864369282 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369282) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_2310 RUPResearch.KernelBase.u551912243818 a148864369282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415810 a561181229698 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229698) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_3120 RUPResearch.KernelBase.u551911850602 a561181229698 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a140125413530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125414042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125415578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125446298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125544602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125937818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a174485151898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174493540506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r108 : RobS (insert first (PHP 5 4)) 1 (↑a140125413530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a140125413530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140125413530 a140125414042 (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125414042) ((2,3),true) ((4,1),false) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u551912243818 a140125414042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140125413530 a140125413530 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125414042 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125414042) ((2,3),true) ((4,1),false) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u551912243818 a140125414042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125415578 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125415578) ((2,3),true) ((4,1),false) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u551912243818 a140125415578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125446298 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125446298) ((2,3),true) ((4,1),false) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u551911850602 a140125446298 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125544602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125544602) ((2,3),true) ((4,1),false) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u551912243818 a140125544602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125937818 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125937818) ((2,3),true) ((4,1),false) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u551912243818 a140125937818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a174493540506 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493540506) ((4,1),false) ((4,1),false) (good_php_transport p5_21304 p4_0123 u174392877216 a174493540506 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a174586341530 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a148866474650 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a148715348122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148715348122) ((2,3),true) ((4,1),false) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u551912243818 a148715348122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a174485151898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174485151898) ((4,1),false) ((4,1),false) (good_php_transport p5_04312 p4_1302 RUPResearch.KernelBase.u551912243818 a174485151898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140125413530 a140125413530 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140125413530 a689881227418 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689881227418) ((2,3),true) ((4,1),false) (good_php_transport p5_03412 p4_3012 RUPResearch.KernelBase.u551911850602 a689881227418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a713099315240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099315752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099323432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099348008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713133001257 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r109 : RobS (insert first (PHP 5 4)) 1 (↑a713099315240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a713099315240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a713099315240 a713133001257 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001257) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_0321 u561055433322 a713133001257 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a713099315240 a713133001257 ((0,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001257) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_0321 u561055433322 a713133001257 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713099315240 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315240 a713099315240 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315240 a713133001385 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713099315752 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099315752) ((2,3),true) ((3,2),true) (good_php_transport p5_41023 p4_0231 RUPResearch.KernelBase.u551912243818 a713099315752 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713099315240 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315240 a713099323432 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099323432) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2031 RUPResearch.KernelBase.u551911850602 a713099323432 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713099348008 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099348008) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u551912243818 a713099348008 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713099446312 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099446312) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_0231 RUPResearch.KernelBase.u551912243818 a713099446312 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713099315240 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315240 a713101412392 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101412392) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_2031 RUPResearch.KernelBase.u551911850602 a713101412392 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713107703848 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107703848) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_2301 RUPResearch.KernelBase.u551912243818 a713107703848 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713132869672 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713132869672) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_0231 RUPResearch.KernelBase.u551912243818 a713132869672 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713099315240 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315240 a713636186152 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713636186152) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_2031 RUPResearch.KernelBase.u551911850602 a713636186152 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a715246798888 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715246798888) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_2301 RUPResearch.KernelBase.u551912243818 a715246798888 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315240 a713099315240 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a713099315240 a713099315240 ((4,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315240 a713099315240 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315240 a713099315240 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558379434665 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379436713 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379442857 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379467433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379958953 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558381531817 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558387823273 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558513652393 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558916305577 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a560526918313 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a661997626025 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r110 : RobS (insert first (PHP 5 4)) 1 (↑a558379434665 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a558379434665 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558379434665 a558379436713 (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a558379434665 a558379434665 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379436713 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379442857 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379442857) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2310 RUPResearch.KernelBase.u551912243818 a558379442857 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379467433 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379467433) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3120 RUPResearch.KernelBase.u551911850602 a558379467433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558379958953 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379958953) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1320 RUPResearch.KernelBase.u551912243818 a558379958953 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558381531817 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558381531817) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2310 RUPResearch.KernelBase.u551912243818 a558381531817 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558387823273 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558387823273) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3120 RUPResearch.KernelBase.u551911850602 a558387823273 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a558513652393 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558513652393) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u551912243818 a558513652393 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558916305577 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558916305577) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2310 RUPResearch.KernelBase.u551912243818 a558916305577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a560526918313 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526918313) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3120 RUPResearch.KernelBase.u551911850602 a560526918313 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379434665 a661997626025 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a661997626025) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_1302 RUPResearch.KernelBase.u689889647210 a661997626025 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a713133001385 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558379434665 a558379434665 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146062574249 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062576297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062582441 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062607017 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146063098537 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146064671401 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146070962857 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146196791977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a146599445161 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a148210057897 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a457456124585 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r111 : RobS (insert first (PHP 5 4)) 1 (↑a146062574249 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146062574249 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146062574249 a146062576297 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a146062574249 a146062574249 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146062576297 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062582441 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062582441) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2130 RUPResearch.KernelBase.u551911850602 a146062582441 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062607017 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062607017) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2310 RUPResearch.KernelBase.u551912243818 a146062607017 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146063098537 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146063098537) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u551912243818 a146063098537 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146064671401 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146064671401) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2130 RUPResearch.KernelBase.u551911850602 a146064671401 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146070962857 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146070962857) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_2310 RUPResearch.KernelBase.u551912243818 a146070962857 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a146196791977 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146196791977) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551912243818 a146196791977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146599445161 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599445161) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2130 RUPResearch.KernelBase.u551911850602 a146599445161 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a148210057897 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148210057897) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2310 RUPResearch.KernelBase.u551912243818 a148210057897 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a457456124585 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457456124585) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_1203 RUPResearch.KernelBase.u689889647210 a457456124585 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146062574249 a146062574249 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062574249 a713133001385 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

#print axioms r111

end RUPResearch.KernelDominance7
