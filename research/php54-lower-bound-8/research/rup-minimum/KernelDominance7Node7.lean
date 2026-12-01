import KernelDominance7Node6

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a713099315210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099315722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099323402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099347978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713638291482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r112 : RobS (insert first (PHP 5 4)) 1 (↑a713099315210 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a713099315210 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a713099315210 a713638291482 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291482) ((2,3),true) ((3,3),true) (good_php_transport p5_41203 p4_2301 u561055433322 a713638291482 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a713099315210 a713099315210 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315210 a713099315210 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a713099315210 a713638291482 ((0,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291482) ((2,3),true) ((3,3),true) (good_php_transport p5_41203 p4_2301 u561055433322 a713638291482 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713638291610 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713099315722 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099315722) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_0231 RUPResearch.KernelBase.u551911850602 a713099315722 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713099315210 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315210 a713099323402 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099323402) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_0231 RUPResearch.KernelBase.u551912243818 a713099323402 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713099347978 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099347978) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_0321 RUPResearch.KernelBase.u551912243818 a713099347978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713099446282 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713099446282) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0231 RUPResearch.KernelBase.u551911850602 a713099446282 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713099315210 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315210 a713101412362 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713101412362) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_0231 RUPResearch.KernelBase.u551912243818 a713101412362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713107703818 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713107703818) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_0321 RUPResearch.KernelBase.u551912243818 a713107703818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713132869642 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713132869642) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_0231 RUPResearch.KernelBase.u551911850602 a713132869642 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713099315210 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315210 a713636186122 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713636186122) ((2,3),true) ((3,3),true) (good_php_transport p5_40312 p4_0231 RUPResearch.KernelBase.u551912243818 a713636186122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a715246798858 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715246798858) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_0321 RUPResearch.KernelBase.u551912243818 a715246798858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a713099315210 a713099315210 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a713099315210 a713099315210 ((4,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315210 a713099315210 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315210 a713099315210 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a10771104425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771106473 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771112617 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771137193 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771628713 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10773201577 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10779493033 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a45130842793 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r113 : RobS (insert first (PHP 5 4)) 1 (↑a10771104425 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10771104425 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10771104425 a10771106473 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a10771104425 a10771104425 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771106473 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771112617 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771112617) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2310 RUPResearch.KernelBase.u551912243818 a10771112617 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771137193 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771137193) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3120 RUPResearch.KernelBase.u551911850602 a10771137193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771628713 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771628713) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1320 RUPResearch.KernelBase.u551912243818 a10771628713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10773201577 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10773201577) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_2310 RUPResearch.KernelBase.u551912243818 a10773201577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10779493033 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10779493033) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_3120 RUPResearch.KernelBase.u551911850602 a10779493033 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a148614816425 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a45735348905 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a45130842793 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45130842793) ((4,1),false) ((4,1),false) (good_php_transport p5_04312 p4_1320 RUPResearch.KernelBase.u551912243818 a45130842793 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a148210057897 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148210057897) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2310 RUPResearch.KernelBase.u551912243818 a148210057897 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a560526918313 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526918313) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3120 RUPResearch.KernelBase.u551911850602 a560526918313 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a11425415690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425423882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45785154058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148866474522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r114 : RobS (insert first (PHP 5 4)) 1 (↑a11425415690 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11425415690 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415690 a148866474522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474522) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_2310 u561055433322 a148866474522 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a11425415690 a148866474522 ((0,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474522) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_2310 u561055433322 a148866474522 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a148866474650 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425417738 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425417738) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1230 RUPResearch.KernelBase.u551911850602 a11425417738 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425423882 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425423882) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1230 RUPResearch.KernelBase.u551912243818 a11425423882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425448458 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425448458) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1320 RUPResearch.KernelBase.u551912243818 a11425448458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425939978 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425939978) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551911850602 a11425939978 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a11427512842 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512842) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_1230 RUPResearch.KernelBase.u551912243818 a11427512842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a45793542666 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542666) ((4,1),false) ((4,1),false) (good_php_transport p5_01432 p4_2301 u174392877216 a45793542666 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11425415690 a11425415690 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a11425415690 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415690 a45785154058 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154058) ((4,1),false) ((4,1),false) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551911850602 a45785154058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a148864369162 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369162) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551912243818 a148864369162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415690 a561181229578 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229578) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_1320 RUPResearch.KernelBase.u551912243818 a561181229578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a138112147610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112148122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112149658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112180378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112278682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112671898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138120536218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a172471885978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r115 : RobS (insert first (PHP 5 4)) 1 (↑a138112147610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a138112147610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138112147610 a138112148122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112148122) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551912243818 a138112148122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138112147610 a138112147610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138112147610 a138112147610 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a138112147610 a138112147610 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138112147610 a138112147610 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138112147610 a138112148122 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112148122) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551912243818 a138112148122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a138112149658 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112149658) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1032 RUPResearch.KernelBase.u551911850602 a138112149658 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a138112147610 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138112147610 a138112180378 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112180378) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u551912243818 a138112180378 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a138112278682 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112278682) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u551912243818 a138112278682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a138112671898 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112671898) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1032 RUPResearch.KernelBase.u551911850602 a138112671898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a138112147610 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138112147610 a138120536218 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120536218) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_1302 RUPResearch.KernelBase.u551912243818 a138120536218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a688983679130 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a138112147610 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138112147610 a138112147610 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138112147610 a148866474650 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a146702082202 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146702082202) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0132 RUPResearch.KernelBase.u551912243818 a146702082202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a172471885978 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172471885978) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1032 RUPResearch.KernelBase.u551911850602 a172471885978 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138112147610 a138112147610 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138112147610 a687867961498 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687867961498) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u551912243818 a687867961498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8757838505 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757840553 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757846697 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8757871273 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a8758362793 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a8759935657 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a8766227113 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a43117576873 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

theorem r116 : RobS (insert first (PHP 5 4)) 1 (↑a8757838505 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8757838505 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8757838505 a8757840553 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8757838505 a8757838505 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757840553 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757846697 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757846697) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1230 RUPResearch.KernelBase.u551912243818 a8757846697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757871273 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757871273) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u551912243818 a8757871273 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8758362793 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362793) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u551911850602 a8758362793 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8759935657 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8759935657) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1230 RUPResearch.KernelBase.u551912243818 a8759935657 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8766227113 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8766227113) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_1320 RUPResearch.KernelBase.u551912243818 a8766227113 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a560132686505 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a148614816425 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a8757838505 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757838505 a43117576873 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117576873) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551911850602 a43117576873 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a146196791977 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146196791977) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u551912243818 a146196791977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8757838505 a558513652393 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558513652393) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u551912243818 a558513652393 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a11425415714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425423906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45785154082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785680422 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r117 : RobS (insert first (PHP 5 4)) 1 (↑a11425415714 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11425415714 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415714 a45785680422 (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680422) ((4,1),false) ((4,1),false) (good_php_transport p5_31204 p4_1320 u561055433322 a45785680422 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415714 a11425415714 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a11425415714 a45785680422 ((0,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680422) ((4,1),false) ((4,1),false) (good_php_transport p5_31204 p4_1320 u561055433322 a45785680422 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a11425415714 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415714 a45785680550 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a11425415714 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415714 a11425417762 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425417762) ((2,3),true) ((4,1),false) (good_php_transport p5_31024 p4_1230 RUPResearch.KernelBase.u551912243818 a11425417762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a11425423906 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425423906) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_2130 RUPResearch.KernelBase.u551911850602 a11425423906 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a11425448482 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425448482) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_2310 RUPResearch.KernelBase.u551912243818 a11425448482 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a11425415714 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415714 a11425940002 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11425940002) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_1230 RUPResearch.KernelBase.u551912243818 a11425940002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a11427512866 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11427512866) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_2130 RUPResearch.KernelBase.u551911850602 a11427512866 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a45793542690 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542690) ((4,1),false) ((4,1),false) (good_php_transport p5_41230 p4_1203 u174392877090 a45793542690 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inr (branch_weaken a11425415714 a11425415714 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415714 a11425415714 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415714 a11425415714 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415714 a11425415714 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415714 a11425415714 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415714 a45785154082 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154082) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_1230 RUPResearch.KernelBase.u551912243818 a45785154082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a148864369186 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369186) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_2130 RUPResearch.KernelBase.u551911850602 a148864369186 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11425415714 a561181229602 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229602) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_2310 RUPResearch.KernelBase.u551912243818 a561181229602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a138011484314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011484826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011486362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011517082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011615386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138012008602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138019872922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a172371222682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r118 : RobS (insert first (PHP 5 4)) 1 (↑a138011484314 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a138011484314 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138011484314 a138011484826 (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011484826) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551911850602 a138011484826 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a138011484314 a138011484314 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138011484826 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011484826) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551911850602 a138011484826 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011486362 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011486362) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0132 RUPResearch.KernelBase.u551912243818 a138011486362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138011517082 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011517082) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u551912243818 a138011517082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011615386 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011615386) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u551911850602 a138011615386 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138012008602 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138012008602) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_0132 RUPResearch.KernelBase.u551912243818 a138012008602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a138019872922 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019872922) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u551912243818 a138019872922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a688983679130 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a174586341530 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a146601418906 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601418906) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u551911850602 a146601418906 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a172371222682 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172371222682) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u551912243818 a172371222682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a138011484314 a138011484314 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138011484314 a687767298202 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687767298202) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u551912243818 a687767298202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a9160491689 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160493737 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160499881 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160524457 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a9161015977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9162588841 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a9168880297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a43520230057 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false)}

theorem r119 : RobS (insert first (PHP 5 4)) 1 (↑a9160491689 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9160491689 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9160491689 a9160493737 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160493737) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551912243818 a9160493737 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a9160491689 a9160491689 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a9160491689 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a9160491689 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a9160491689 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a9160491689 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a9160493737 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160493737) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551912243818 a9160493737 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a9160499881 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160499881) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_2130 RUPResearch.KernelBase.u551911850602 a9160499881 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a9160524457 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160524457) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_2310 RUPResearch.KernelBase.u551912243818 a9160524457 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a9160491689 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a9161015977 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9161015977) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u551912243818 a9161015977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a9162588841 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9162588841) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_2130 RUPResearch.KernelBase.u551911850602 a9162588841 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a9168880297 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9168880297) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_2310 RUPResearch.KernelBase.u551912243818 a9168880297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a9160491689 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a560132686505 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a9160491689 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a45735348905 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a9160491689 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9160491689 a43520230057 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43520230057) ((4,1),false) ((4,1),false) (good_php_transport p5_04312 p4_1230 RUPResearch.KernelBase.u551912243818 a43520230057 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a146599445161 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599445161) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2130 RUPResearch.KernelBase.u551911850602 a146599445161 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9160491689 a558916305577 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558916305577) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2310 RUPResearch.KernelBase.u551912243818 a558916305577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a137985925280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985925792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985927328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985958048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a172345663648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r120 : RobS (insert first (PHP 5 4)) 1 (↑a137985925280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137985925280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137985925280 a172479883430 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137985925280 a172479883430 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a146609414825 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a137985925280 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925280 a137985925280 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925280 a137985925792 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985925792) ((3,3),true) ((4,1),false) (good_php_transport p5_21034 p4_0312 RUPResearch.KernelBase.u551912243818 a137985925792 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a137985927328 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985927328) ((3,3),true) ((4,1),false) (good_php_transport p5_21034 p4_1302 RUPResearch.KernelBase.u551912243818 a137985927328 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a137985925280 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925280 a137985958048 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985958048) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_3012 RUPResearch.KernelBase.u551911850602 a137985958048 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a137985925280 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925280 a137985925280 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137985925280 a137985925280 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925280 a137985925280 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925280 a138019479712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479712) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u551912243818 a138019479712 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a138120143008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120143008) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u551912243818 a138120143008 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a137985925280 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925280 a174493147296 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493147296) ((4,1),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 u174392877216 a174493147296 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a146575859872 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575859872) ((3,3),true) ((4,1),false) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u551912243818 a146575859872 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a172345663648 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345663648) ((4,1),false) ((4,1),false) (good_php_transport p5_24013 p4_1302 RUPResearch.KernelBase.u551912243818 a172345663648 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925280 a137985925280 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925280 a687741739168 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739168) ((3,3),true) ((4,1),false) (good_php_transport p5_20413 p4_3012 RUPResearch.KernelBase.u551911850602 a687741739168 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a551913816170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913816682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913818218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913824362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a586273554538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r121 : RobS (insert first (PHP 5 4)) 1 (↑a551913816170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551913816170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551913816170 a551913816682 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913816682) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u551912243818 a551913816682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551913816170 a551913816170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551913816170 a551913816170 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551913816170 a551913816170 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551913816170 a551913816170 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551913816170 a551913816682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913816682) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u551912243818 a551913816682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a551913818218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913818218) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u551912243818 a551913818218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a551913824362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913824362) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_2013 RUPResearch.KernelBase.u551911850602 a551913824362 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a551913816170 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551913816170 a586408167530 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a560537895530 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a551913816170 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551913816170 a551913816170 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551913816170 a551947370602 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551947370602) ((3,2),true) ((4,1),false) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u551912243818 a551947370602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a552048033898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552048033898) ((3,2),true) ((4,1),false) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u551912243818 a552048033898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a586810425450 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586810425450) ((4,1),false) ((4,1),false) (good_php_transport p5_21304 p4_0132 u174392877216 a586810425450 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a551913816170 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551913816170 a560503750762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560503750762) ((3,2),true) ((4,1),false) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u551912243818 a560503750762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a586273554538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586273554538) ((4,1),false) ((4,1),false) (good_php_transport p5_04213 p4_1203 RUPResearch.KernelBase.u551912243818 a586273554538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a689352769642 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689352769642) ((3,2),true) ((4,1),false) (good_php_transport p5_02413 p4_2013 RUPResearch.KernelBase.u551911850602 a689352769642 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551913816170 a551913816170 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137986318490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a137986319002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a137986320538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a137986351258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a172346056858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r122 : RobS (insert first (PHP 5 4)) 1 (↑a137986318490 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137986318490 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137986318490 a137986319002 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986319002) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u551912243818 a137986319002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137986318490 a137986318490 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137986318490 a137986318490 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137986318490 a137986318490 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137986318490 a137986318490 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137986318490 a137986319002 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986319002) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u551912243818 a137986319002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a137986320538 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986320538) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u551912243818 a137986320538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a137986318490 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137986318490 a137986351258 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986351258) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u551911850602 a137986351258 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a172480669850 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a146610397850 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a137986318490 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137986318490 a137986318490 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137986318490 a138019872922 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019872922) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u551912243818 a138019872922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a138120536218 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120536218) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_1302 RUPResearch.KernelBase.u551912243818 a138120536218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a137986318490 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137986318490 a174493540506 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493540506) ((4,1),false) ((4,1),false) (good_php_transport p5_21304 p4_0123 u174392877216 a174493540506 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a146576253082 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146576253082) ((3,3),true) ((4,1),false) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u551912243818 a146576253082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a172346056858 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172346056858) ((4,1),false) ((4,1),false) (good_php_transport p5_04213 p4_1302 RUPResearch.KernelBase.u551912243818 a172346056858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137986318490 a137986318490 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137986318490 a687742132378 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687742132378) ((3,3),true) ((4,1),false) (good_php_transport p5_02413 p4_3012 RUPResearch.KernelBase.u551911850602 a687742132378 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a137985925160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985925672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985927208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985957928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a146609414697 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a172345663528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r123 : RobS (insert first (PHP 5 4)) 1 (↑a137985925160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137985925160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137985925160 a146609414697 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414697) ((3,3),true) ((4,1),false) (good_php_transport p5_21304 p4_0312 u561055433322 a146609414697 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a137985925160 a146609414697 ((0,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414697) ((3,3),true) ((4,1),false) (good_php_transport p5_21304 p4_0312 u561055433322 a146609414697 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a137985925160 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925160 a137985925160 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925160 a146609414825 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a137985925672 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985925672) ((3,3),true) ((4,1),false) (good_php_transport p5_21034 p4_0132 RUPResearch.KernelBase.u551912243818 a137985925672 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a137985927208 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985927208) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_1032 RUPResearch.KernelBase.u551911850602 a137985927208 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a137985925160 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925160 a137985957928 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985957928) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u551912243818 a137985957928 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a137985925160 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925160 a137985925160 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137985925160 a137985925160 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925160 a137985925160 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925160 a138019479592 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479592) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_0132 RUPResearch.KernelBase.u551912243818 a138019479592 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a138120142888 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120142888) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_1032 RUPResearch.KernelBase.u551911850602 a138120142888 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a137985925160 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925160 a174493147176 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493147176) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_0321 u174392877216 a174493147176 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a146575859752 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575859752) ((3,3),true) ((4,1),false) (good_php_transport p5_24013 p4_0132 RUPResearch.KernelBase.u551912243818 a146575859752 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a172345663528 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345663528) ((4,1),false) ((4,1),false) (good_php_transport p5_20413 p4_1032 RUPResearch.KernelBase.u551911850602 a172345663528 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925160 a137985925160 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925160 a687741739048 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739048) ((3,3),true) ((4,1),false) (good_php_transport p5_20413 p4_1302 RUPResearch.KernelBase.u551912243818 a687741739048 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a551912243306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912243818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912245354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912251498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a560535798378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a586271981674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r124 : RobS (insert first (PHP 5 4)) 1 (↑a551912243306 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551912243306 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551912243306 a551912243818 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912243818) ((3,2),true) ((4,1),false) RUPResearch.KernelBase.good551912243818 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551912243306 a551912243306 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a551912243818 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912243818) ((3,2),true) ((4,1),false) RUPResearch.KernelBase.good551912243818 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912245354 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912245354) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u551911850602 a551912245354 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912251498 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912251498) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u551912243818 a551912251498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551912243306 a560535798378 ((2,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535798378) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_0213 u561055433322 a560535798378 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a560537895530 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a551945797738 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945797738) ((3,2),true) ((4,1),false) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u551912243818 a551945797738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a552046461034 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046461034) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u551911850602 a552046461034 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a586808852586 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808852586) ((4,1),false) ((4,1),false) (good_php_transport p5_21403 p4_0231 u174392877216 a586808852586 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a560502177898 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560502177898) ((3,2),true) ((4,1),false) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u551912243818 a560502177898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a586271981674 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271981674) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u551911850602 a586271981674 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a689351196778 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689351196778) ((3,2),true) ((4,1),false) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u551912243818 a689351196778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137978454170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978454682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978456218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978486938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a172338192538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r125 : RobS (insert first (PHP 5 4)) 1 (↑a137978454170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137978454170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137978454170 a137978454682 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978454682) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551912243818 a137978454682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137978454170 a137978454170 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a137978454682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978454682) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551912243818 a137978454682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a137978456218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978456218) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1032 RUPResearch.KernelBase.u551911850602 a137978456218 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a137978486938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978486938) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u551912243818 a137978486938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a689886109850 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a146610397850 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a138012008602 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138012008602) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_0132 RUPResearch.KernelBase.u551912243818 a138012008602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a138112671898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112671898) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1032 RUPResearch.KernelBase.u551911850602 a138112671898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a140125937818 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125937818) ((2,3),true) ((4,1),false) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u551912243818 a140125937818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a146568388762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146568388762) ((2,3),true) ((3,3),true) (good_php_transport p5_04213 p4_0132 RUPResearch.KernelBase.u551912243818 a146568388762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a172338192538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172338192538) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1032 RUPResearch.KernelBase.u551911850602 a172338192538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a687734268058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687734268058) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u551912243818 a687734268058 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a137985925154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985925666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985927202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985957922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a172345663522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172479883302 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r126 : RobS (insert first (PHP 5 4)) 1 (↑a137985925154 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137985925154 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137985925154 a172479883302 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883302) ((4,1),false) ((4,1),false) (good_php_transport p5_21304 p4_1302 u561055433322 a172479883302 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137985925154 a172479883302 ((0,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883302) ((4,1),false) ((4,1),false) (good_php_transport p5_21304 p4_1302 u561055433322 a172479883302 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a172479883430 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925666 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985925666) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_0132 RUPResearch.KernelBase.u551911850602 a137985925666 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985927202 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985927202) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_0132 RUPResearch.KernelBase.u551912243818 a137985927202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a137985957922 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985957922) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u551912243818 a137985957922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137985925154 a137985925154 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a138019479586 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479586) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551911850602 a138019479586 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a138120142882 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120142882) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551912243818 a138120142882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a174493147170 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493147170) ((4,1),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 u174392877090 a174493147170 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a146575859746 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575859746) ((3,3),true) ((4,1),false) (good_php_transport p5_20413 p4_0132 RUPResearch.KernelBase.u551911850602 a146575859746 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a172345663522 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345663522) ((4,1),false) ((4,1),false) (good_php_transport p5_20413 p4_0132 RUPResearch.KernelBase.u551912243818 a172345663522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a687741739042 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739042) ((3,3),true) ((4,1),false) (good_php_transport p5_20413 p4_0312 RUPResearch.KernelBase.u551912243818 a687741739042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a551911850090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911850602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911852138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911858282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a586271588458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586406070378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r127 : RobS (insert first (PHP 5 4)) 1 (↑a551911850090 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911850090 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911850090 a551911850602 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911850602) ((3,2),true) ((4,1),false) RUPResearch.KernelBase.good551911850602 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911850090 a551911850090 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551911850602 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911850602) ((3,2),true) ((4,1),false) RUPResearch.KernelBase.good551911850602 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911852138 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911852138) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u551912243818 a551911852138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911858282 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911858282) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u551912243818 a551911858282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911850090 a586406070378 ((2,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406070378) ((4,1),false) ((4,1),false) (good_php_transport p5_01324 p4_1203 u561055433322 a586406070378 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a586408167530 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551945404522 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945404522) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551911850602 a551945404522 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a552046067818 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046067818) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551912243818 a552046067818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a586808459370 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808459370) ((4,1),false) ((4,1),false) (good_php_transport p5_21304 p4_0132 u174392877090 a586808459370 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a560501784682 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501784682) ((3,2),true) ((4,1),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u551911850602 a560501784682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a586271588458 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271588458) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u551912243818 a586271588458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a689350803562 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350803562) ((3,2),true) ((4,1),false) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u551912243818 a689350803562 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r127

end RUPResearch.KernelDominance7
