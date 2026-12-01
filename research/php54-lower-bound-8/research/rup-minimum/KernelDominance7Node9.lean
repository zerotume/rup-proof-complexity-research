import KernelDominance7Node8

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8623628969 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false)}

def a42983367337 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r144 : RobS (insert first (PHP 5 4)) 1 (↑a8623628969 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623628969 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623628969 a560535333545 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623628969 a8623628969 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a560535333545 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a43118143145 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8624153257 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624153257) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1230 RUPResearch.KernelBase.u551912243818 a8624153257 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8625726121 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625726121) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2130 RUPResearch.KernelBase.u551911850602 a8625726121 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8632017577 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632017577) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_2310 RUPResearch.KernelBase.u551912243818 a8632017577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a8757846697 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757846697) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1230 RUPResearch.KernelBase.u551912243818 a8757846697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a9160499881 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160499881) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2130 RUPResearch.KernelBase.u551911850602 a9160499881 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a10771112617 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771112617) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2310 RUPResearch.KernelBase.u551912243818 a10771112617 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a8623628969 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623628969 a42983367337 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983367337) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_1230 RUPResearch.KernelBase.u551912243818 a42983367337 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a146062582441 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062582441) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2130 RUPResearch.KernelBase.u551911850602 a146062582441 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623628969 a558379442857 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379442857) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2310 RUPResearch.KernelBase.u551912243818 a558379442857 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8623622825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false)}

def a42983361193 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r145 : RobS (insert first (PHP 5 4)) 1 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623622825 a560535333545 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623622825 a8623622825 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a560535333545 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,2),true) ((4,1),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146601581225 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8624147113 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8625719977 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625719977) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551912243818 a8625719977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8632011433 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632011433) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u551912243818 a8632011433 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8757840553 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a9160493737 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160493737) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551912243818 a9160493737 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a10771106473 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a42983361193 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983361193) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551911850602 a42983361193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146062576297 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a558379436713 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a689342251008 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,2),false),((4,3),false)}

def a689342251010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342251016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342251040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342251136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342251520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342253056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342259200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342283776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342382080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689342775296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689344348160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689349230720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,2),false),((4,3),false)}

def a689350639616 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689350666880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a689375805440 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,2),false),((4,3),false)}

def a689476468736 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689780564000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a728030642690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r146 : RobS (insert first (PHP 5 4)) 2 (↑a689342251008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a689342251008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a689342251008 a689342251010 (by decide +kernel) (cube_mono a689342251010 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a689342251008 a689342251010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251010 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a689342251008 a689342251016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251016 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a689342251008 a689342251040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251040 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a689342251008 a689342251136 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251136 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a689342251008 a689342251520 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251520 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a689342251008 a689342253056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342253056 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a689342251008 a689342259200 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342259200 a689350666880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a689350672490 a689350666880 (by decide +kernel) (by decide +kernel) r92)))
  · exact Or.inl (branch_weaken a689342251008 a689342283776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342283776 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a689342251008 a689342382080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342382080 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689342775296 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342775296 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689344348160 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689344348160 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689350639616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689350639616 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a689342251008 a689375805440 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a689375805440 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689476468736 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a689476468736 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a689342251008 a689879121920 ((3,2),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a689342251008 a689342251008 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689342251008 a715246798856 ((4,0),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a689342251008 a728030642690 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a728030642690) (by decide +kernel) (transport p5_43012 p4_3120 a551911719530 a728030642690 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a689342251008 a689342251008 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689342251008 a689342251008 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a560493232128 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,3),false)}

def a560493232130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493232640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493234176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493240320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493264896 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493363200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560493756416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560495329280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a560500211840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,0),false),((4,3),false)}

def a560501620736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560501648000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a560627449856 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a561030103040 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a664111423520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r147 : RobS (insert first (PHP 5 4)) 2 (↑a560493232128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a560493232128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560493232128 a560493232130 (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560493232128 a560493232130 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a560493232128 a560493232136 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232136 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a560493232128 a560493232160 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232160 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a560493232128 a560493232256 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232256 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a560493232128 a560493232640 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232640 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a560493232128 a560493234176 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493234176 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a560493232128 a560493240320 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493240320 a560501648000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a560501653610 a560501648000 (by decide +kernel) (by decide +kernel) r93)))
  · exact Or.inl (branch_weaken a560493232128 a560493264896 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493264896 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a560493232128 a560493363200 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493363200 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a560493232128 a560493756416 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493756416 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a560493232128 a560495329280 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a560495329280 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a560493232128 a560501620736 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560501620736 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a560493232128 a560526786560 ((3,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a560493232128 a560627449856 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a560627449856 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a560493232128 a561030103040 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a561030103040 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560493232128 a664111423520 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a664111423520) (by decide +kernel) (transport p5_43012 p4_3012 a551911719530 a664111423520 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a560493232128 a715246798856 ((4,2),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a560493232128 a560493232128 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false)}

def a552037515264 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,3),false)}

def a552037515266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037517312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037523456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037548032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037646336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552038039552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552039612416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552044494976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552045903872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045931136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a586397253632 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r148 : RobS (insert first (PHP 5 4)) 2 (↑a552037515264 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a552037515264 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552037515264 a552037515266 (by decide +kernel) (cube_mono a552037515266 a552045936746 (by decide +kernel) r94))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552037515264 a552037515266 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515266 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a552037515264 a552037515272 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515272 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a552037515264 a552037515296 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515296 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a552037515264 a552037515392 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515392 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a552037515264 a552037515776 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515776 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a552037515264 a552037517312 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037517312 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a552037515264 a552037523456 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037523456 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r94)))
  · exact Or.inl (branch_weaken a552037515264 a552037548032 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037548032 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a552037515264 a552037646336 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037646336 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552037515264 a552038039552 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552038039552 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552037515264 a552039612416 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552039612416 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552037515264 a552045903872 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552045903872 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a552037515264 a689780564000 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552037515264 a561181229570 ((3,2),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552037515264 a560627449856 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560627449856 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a552037515264 a586397253632 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586397253632) (by decide +kernel) (transport p5_34012 p4_1302 a2570 a586397253632 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a552037515264 a689476468736 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689476468736 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false)}

def a552440168448 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,3),false)}

def a552440168450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440168456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440168480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440168576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440168960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440170496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440176640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440201216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440299520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440692736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a552442265600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,3),false)}

def a552447148160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,3),false)}

def a586799906816 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586808295424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586808322688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a586901096456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r149 : RobS (insert first (PHP 5 4)) 2 (↑a552440168448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a552440168448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552440168448 a552440168450 (by decide +kernel) (cube_mono a552440168450 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552440168448 a552440168450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168450 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a552440168448 a552440168456 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168456 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a552440168448 a552440168480 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168480 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a552440168448 a552440168576 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168576 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a552440168448 a552440168960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168960 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a552440168448 a552440170496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440170496 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a552440168448 a552440176640 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440176640 a586808322688 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a586808328298 a586808322688 (by decide +kernel) (by decide +kernel) r96)))
  · exact Or.inl (branch_weaken a552440168448 a552440201216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440201216 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a552440168448 a552440299520 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440299520 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552440168448 a552440692736 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440692736 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552440168448 a552442265600 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552442265600 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552440168448 a586808295424 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586808295424 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a552440168448 a586901096456 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a552440168448 a561181229570 ((3,1),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a552440168448 a552440168448 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552440168448 a552440168448 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552440168448 a561030103040 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a561030103040 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a552440168448 a586799906816 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586799906816) (by decide +kernel) (transport p5_43012 p4_3120 a8714 a586799906816 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a552440168448 a689879121920 ((4,2),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a552440168448 a552440168448 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551936851968 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,3),false)}

def a551936851970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936851976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936854016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936860160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936884736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936983040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551937376256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551938949120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551943831680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551945240576 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945267840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a586296590336 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r150 : RobS (insert first (PHP 5 4)) 2 (↑a551936851968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551936851968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551936851968 a551936851970 (by decide +kernel) (cube_mono a551936851970 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551936851968 a551936851970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851970 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a551936851968 a551936851976 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851976 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a551936851968 a551936852000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852000 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a551936851968 a551936852096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852096 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a551936851968 a551936852480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852480 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a551936851968 a551936854016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936854016 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a551936851968 a551936860160 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936860160 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r95)))
  · exact Or.inl (branch_weaken a551936851968 a551936884736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936884736 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a551936851968 a551936983040 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936983040 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a551936851968 a551937376256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551937376256 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a551936851968 a551938949120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551938949120 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a551936851968 a551945240576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551945240576 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551936851968 a689780564000 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551936851968 a586901096456 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551936851968 a560526786560 ((4,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a551936851968 a586296590336 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586296590336) (by decide +kernel) (transport p5_34012 p4_3012 a8714 a586296590336 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a551936851968 a689375805440 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689375805440 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a687731638272 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,2),false),((4,3),false)}

def a687731638274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731638280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731638304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731638400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731638784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731640320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731646464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731671040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687731769344 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687732162560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733735424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733774880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

def a687740026880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687765192704 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687865856000 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a688981573760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

def a726420029954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r151 : RobS (insert first (PHP 5 4)) 2 (↑a687731638272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687731638272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687731638272 a687731638274 (by decide +kernel) (cube_mono a687731638274 a687733743770 (by decide +kernel) r104))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687731638272 a687731638274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638274 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687731638272 a687731638280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638280 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687731638272 a687731638304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638304 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687731638272 a687731638400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638400 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687731638272 a687731638784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638784 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687731638272 a687731640320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731640320 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687731638272 a687731646464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731646464 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687731638272 a687731671040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731671040 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687731638272 a687731769344 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731769344 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a687731638272 a687732162560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687732162560 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a687731638272 a687733735424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687733735424 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a687731638272 a687740026880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687740026880 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a687731638272 a687765192704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687765192704 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687731638272 a687865856000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687865856000 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687731638272 a687731638272 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687731638272 a689879121920 ((3,3),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a687731638272 a713636186120 ((4,0),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a687731638272 a726420029954 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a726420029954) (by decide +kernel) (transport p5_43012 p4_2130 a551911719530 a726420029954 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687731638272 a687731638272 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687731638272 a687731638272 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146565758976 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false),((4,2),false)}

def a146565758978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565758984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565759008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565759104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565759488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565761024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565767168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565791744 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565890048 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146566283264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567856128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567895584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146574147584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146699976704 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a148713242624 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a457959309440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r152 : RobS (insert first (PHP 5 4)) 2 (↑a146565758976 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146565758976 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146565758976 a146565758978 (by decide +kernel) (cube_mono a146565758978 a146567864474 (by decide +kernel) r105))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146565758976 a146565758978 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565758978 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146565758976 a146565758984 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565758984 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146565758976 a146565759008 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759008 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146565758976 a146565759104 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759104 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146565758976 a146565759488 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759488 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146565758976 a146565761024 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565761024 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146565758976 a146565767168 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565767168 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146565758976 a146565791744 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565791744 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146565758976 a146565890048 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565890048 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a146565758976 a146566283264 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146566283264 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a146565758976 a146567856128 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146567856128 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146565758976 a146574147584 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146574147584 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a146565758976 a146599313408 ((3,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a146565758976 a146699976704 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146699976704 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a146565758976 a146565758976 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146565758976 a148713242624 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148713242624 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a146565758976 a146565758976 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146565758976 a457959309440 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457959309440) (by decide +kernel) (transport p5_43012 p4_2013 a551911719530 a457959309440 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146565758976 a146565758976 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146565758976 a713636186120 ((4,3),false) (by decide +kernel) (by decide +kernel) r73)

def a140123308032 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,2),false)}

def a140123308034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123308040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123308064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123308160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123308544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123310080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123316224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123340800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123439104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123832320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125405184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125444640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a174483046400 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174491435008 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174584236040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r153 : RobS (insert first (PHP 5 4)) 2 (↑a140123308032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a140123308032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140123308032 a140123308034 (by decide +kernel) (cube_mono a140123308034 a140125413530 (by decide +kernel) r108))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140123308032 a140123308034 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308034 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a140123308032 a140123308040 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308040 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a140123308032 a140123308064 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308064 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a140123308032 a140123308160 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308160 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a140123308032 a140123308544 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308544 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a140123308032 a140123310080 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123310080 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a140123308032 a140123316224 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123316224 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a140123308032 a140123340800 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123340800 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r108)))
  · exact Or.inl (branch_weaken a140123308032 a140123439104 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123439104 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a140123308032 a140123832320 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123832320 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a140123308032 a140125405184 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140125405184 a140125413530 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a140123308032 a174491435008 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a174491435008 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a140123308032 a174584236040 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34012 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a140123308032 a148864369154 ((3,1),false) (by decide +kernel) (by decide +kernel) r75)
  · exact Or.inl (branch_weaken a140123308032 a140123308032 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140123308032 a140123308032 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140123308032 a148713242624 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148713242624 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a140123308032 a174483046400 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174483046400) (by decide +kernel) (transport p5_43012 p4_2130 a8714 a174483046400 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a140123308032 a140123308032 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140123308032 a689879121920 ((4,3),false) (by decide +kernel) (by decide +kernel) r0)

def a558379302912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,3),false)}

def a558379302914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379302920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379302944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379303040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379303424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379304960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379311104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379335680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379433984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379477250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379827200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558381400064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558387691520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558513520640 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558916173824 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a560132554880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a661997494304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r154 : RobS (insert first (PHP 5 4)) 2 (↑a558379302912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558379302912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558379302912 a558379302914 (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558379302912 a558379302914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558379302912 a558379302920 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302920 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558379302912 a558379302944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302944 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558379302912 a558379303040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303040 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558379302912 a558379303424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303424 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558379302912 a558379304960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379304960 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558379302912 a558379311104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379311104 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558379302912 a558379335680 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379335680 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558379302912 a558379433984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379433984 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558379302912 a558379827200 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379827200 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a558379302912 a558381400064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558381400064 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a558379302912 a558387691520 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558387691520 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379302912 a558513520640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558379302912 a558916173824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558916173824 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558379302912 a560526786560 ((3,3),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379302912 a661997494304 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661997494304) (by decide +kernel) (transport p5_43012 p4_0132 a551911719530 a661997494304 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558379302912 a713132869640 ((4,2),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146062442496 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,2),false)}

def a146062442498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062442504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062442528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062442624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062443008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062444544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062450688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062475264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062573568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062616834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062966784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146064539648 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146070831104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146196660224 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148209926144 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a148614684704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a457455992960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r155 : RobS (insert first (PHP 5 4)) 2 (↑a146062442496 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146062442496 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146062442496 a146062442498 (by decide +kernel) (cube_mono a146062442498 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146062442496 a146062442498 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442498 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146062442496 a146062442504 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442504 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146062442496 a146062442528 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442528 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146062442496 a146062442624 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442624 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146062442496 a146062443008 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062443008 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146062442496 a146062444544 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062444544 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146062442496 a146062450688 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062450688 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146062442496 a146062475264 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062475264 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146062442496 a146062573568 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062573568 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146062442496 a146062966784 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062966784 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a146062442496 a146064539648 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146064539648 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a146062442496 a146070831104 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146070831104 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a146062442496 a146062442496 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062442496 a146196660224 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146196660224 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146062442496 a146599313408 ((3,2),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a146062442496 a148209926144 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148209926144 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146062442496 a146062442496 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062442496 a457455992960 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457455992960) (by decide +kernel) (transport p5_43012 p4_0123 a551911719530 a457455992960 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146062442496 a146062442496 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062442496 a713132869640 ((4,3),false) (by decide +kernel) (by decide +kernel) r74)

def a10770972672 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false)}

def a10770972674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770973184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770974720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770980864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771005440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771103744 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771147010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771496960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10773069824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10779361280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a45130711040 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735217160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r156 : RobS (insert first (PHP 5 4)) 2 (↑a10770972672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10770972672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10770972672 a10770972674 (by decide +kernel) (cube_mono a10770972674 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10770972672 a10770972674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972674 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a10770972672 a10770972680 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972680 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10770972672 a10770972704 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972704 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10770972672 a10770972800 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972800 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10770972672 a10770973184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770973184 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10770972672 a10770974720 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770974720 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a10770972672 a10770980864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770980864 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a10770972672 a10771005440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771005440 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r113)))
  · exact Or.inl (branch_weaken a10770972672 a10771103744 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771103744 a10771104425 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10770972672 a10771496960 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771496960 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10770972672 a10773069824 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10773069824 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10770972672 a10779361280 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10779361280 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a148614684704 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a10770972672 a45735217160 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a45130711040 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45130711040) (by decide +kernel) (transport p5_43012 p4_0132 a8714 a45130711040 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a10770972672 a148209926144 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148209926144 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10770972672 a560526786560 ((4,3),false) (by decide +kernel) (by decide +kernel) r1)

def a138110042112 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,2),false)}

def a138110042114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110042120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110042144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110042240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110042624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110044160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110050304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110074880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110173184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110566400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112139264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112178720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138118430720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a172469780480 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r157 : RobS (insert first (PHP 5 4)) 2 (↑a138110042112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a138110042112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138110042112 a138110042114 (by decide +kernel) (cube_mono a138110042114 a138112147610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138110042112 a138110042114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042114 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a138110042112 a138110042120 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042120 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a138110042112 a138110042144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042144 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a138110042112 a138110042240 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042240 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a138110042112 a138110042624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042624 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a138110042112 a138110044160 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110044160 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a138110042112 a138110050304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110050304 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a138110042112 a138110074880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110074880 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r115)))
  · exact Or.inl (branch_weaken a138110042112 a138110173184 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110173184 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a138110042112 a138110566400 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110566400 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a138110042112 a138112139264 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138112139264 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a138110042112 a138118430720 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138118430720 a138120142880 (by decide +kernel) r79))
  · exact Or.inl (branch_weaken a138110042112 a688981573760 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a138110042112 a138110042112 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138110042112 a138110042112 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138110042112 a148864369154 ((3,3),false) (by decide +kernel) (by decide +kernel) r75)
  · exact Or.inl (branch_weaken a138110042112 a146699976704 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146699976704 a148864369154 (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a138110042112 a172469780480 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a172469780480) (by decide +kernel) (transport p5_34012 p4_1203 a2570 a172469780480 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a138110042112 a138110042112 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138110042112 a687865856000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687865856000 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8757706752 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false)}

def a8757706754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757706880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757707264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757708800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757714944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757739520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757837824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757881090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8758231040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8759803904 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8766095360 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a43117445120 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

theorem r158 : RobS (insert first (PHP 5 4)) 2 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8757706752 a8757706754 (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8757706752 a8757706754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a8757706752 a8757706760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8757706752 a8757706784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706784 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8757706752 a8757706880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706880 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8757706752 a8757707264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757707264 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8757706752 a8757708800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757708800 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a8757706752 a8757714944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757714944 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a8757706752 a8757739520 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757739520 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a8757706752 a8757837824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757837824 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8757706752 a8758231040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8758231040 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8757706752 a8759803904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8759803904 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8757706752 a8766095360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8766095360 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a560132554880 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a148614684704 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a43117445120 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43117445120) (by decide +kernel) (transport p5_34012 p4_0123 a2570 a43117445120 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a8757706752 a146196660224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146196660224 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8757706752 a558513520640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a138009378816 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,2),false)}

def a138009378818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009378824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009378848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009378944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009379328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009380864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009387008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009411584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009509888 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009903104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011475968 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011515424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138017767424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a172369117184 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r159 : RobS (insert first (PHP 5 4)) 2 (↑a138009378816 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a138009378816 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138009378816 a138009378818 (by decide +kernel) (cube_mono a138009378818 a138011484314 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138009378816 a138009378818 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378818 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a138009378816 a138009378824 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378824 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a138009378816 a138009378848 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378848 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a138009378816 a138009378944 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378944 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a138009378816 a138009379328 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009379328 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a138009378816 a138009380864 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009380864 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a138009378816 a138009387008 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009387008 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a138009378816 a138009411584 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009411584 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a138009378816 a138009509888 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009509888 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a138009378816 a138009903104 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009903104 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a138009378816 a138011475968 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138011475968 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a138009378816 a138017767424 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138017767424 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a138009378816 a138009378816 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138009378816 a688981573760 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a138009378816 a138009378816 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138009378816 a174584236040 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34012 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a138009378816 a146599313408 ((4,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a138009378816 a172369117184 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a172369117184) (by decide +kernel) (transport p5_34012 p4_2013 a8714 a172369117184 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a138009378816 a138009378816 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138009378816 a687765192704 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687765192704 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r159

end RUPResearch.KernelDominance7
