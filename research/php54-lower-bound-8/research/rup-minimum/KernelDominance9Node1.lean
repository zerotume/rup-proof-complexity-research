import KernelDominance9Node0

namespace RUPResearch.KernelDominance9

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a551910277250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910277762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910279298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551910285442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a552447148162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,3),false)}

def a560500211842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,0),false),((4,3),false)}

def a586270015618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,1),false),((4,3),false)}

def a586404235430 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689349230722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r16 : RobS (insert first (PHP 5 4)) 1 (↑a551910277250 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551910277250 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551910277250 a689886109850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551910277250 a551910277250 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277250 a689886109850 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a586404235430 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586404235430) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u689889647210 a586404235430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a551910277250 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277250 a551910277762 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551910277762) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u551911850602 a551910277762 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a551910279298 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551910279298) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u551912243818 a551910279298 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a551910285442 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551910285442) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u551912243818 a551910285442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a551910277250 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277250 a551910277250 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277250 a551910277250 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277250 a551910277250 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551910277250 a551910277250 ((2,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277250 a551943831682 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551943831682) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_0123 RUPResearch.KernelBase.u551911850602 a551943831682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a552044494978 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552044494978) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_0123 RUPResearch.KernelBase.u551912243818 a552044494978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a552447148162 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552447148162) ((3,2),false) ((3,2),false) (good_php_transport p5_20314 p4_0213 RUPResearch.KernelBase.u551912243818 a552447148162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a551910277250 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551910277250 a560500211842 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560500211842) ((3,2),false) ((4,1),false) (good_php_transport p5_20413 p4_0123 RUPResearch.KernelBase.u551911850602 a560500211842 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a586270015618 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586270015618) ((4,1),false) ((4,1),false) (good_php_transport p5_20413 p4_0123 RUPResearch.KernelBase.u551912243818 a586270015618 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a689349230722 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689349230722) ((3,2),false) ((4,1),false) (good_php_transport p5_20413 p4_0213 RUPResearch.KernelBase.u551912243818 a689349230722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551910277250 a551910277250 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8623622825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false)}

def a8625719977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8632011433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a8757840553 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a9160493737 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a10771106473 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a42983361193 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a146062576297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146601581225 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a558379436713 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

theorem r17 : RobS (insert first (PHP 5 4)) 1 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623622825 a560535333545 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((2,3),false) ((2,3),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623622825 a8623622825 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a560535333545 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((2,3),false) ((2,3),false) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146601581225 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((3,2),false) ((3,2),false) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8624147113 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8625719977 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625719977) ((2,3),false) ((3,2),false) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551912243818 a8625719977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8632011433 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632011433) ((2,3),false) ((2,3),false) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u551912243818 a8632011433 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8757840553 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((2,3),false) ((3,2),false) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a9160493737 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160493737) ((3,2),false) ((3,2),false) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551912243818 a9160493737 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a10771106473 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((2,3),false) ((3,2),false) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a42983361193 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983361193) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551911850602 a42983361193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146062576297 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a558379436713 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((2,3),false) ((3,2),false) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a131594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false)}

def a136839168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false)}

def a136839170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,1),false)}

def a136839680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((3,1),false)}

def a136841216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((3,1),false)}

def a136847360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a136871936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((3,1),false)}

def a170393600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a673710080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a2284322816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a8726773760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a8768782850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a34496577536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a34496579750 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a34496620040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a137575792640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,2),false)}

def a140025274400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a549892653056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a551911719530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a713101412360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r18 : RobS (insert first (PHP 5 4)) 2 (↑a136839168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a136839168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136839168 a136839170 (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136839168 a136839170 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839170 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839176 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839176 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839200 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839296 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136839680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839680 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136841216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136841216 a34496579750 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496579750) (by decide +kernel) (transport p5_02143 p4_2031 a551911719530 a34496579750 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136847360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136847360 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a136871936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136871936 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136839168 a552044494976 ((2,0),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a136839168 a136839168 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a136839168 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a8768782850 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8768782850) (by decide +kernel) (transport p5_23014 p4_1230 a551911719530 a8768782850 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a136839168 a170393600 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a170393600 a140025274400 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a552044494976 a140025274400 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a136839168 a136839168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136839168 a673710080 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a673710080) (by decide +kernel) (transport p5_23014 p4_1203 a2570 a673710080 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a136839168 a2284322816 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2284322816 a552044494976 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a136839168 a8726773760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726773760 a713101412360 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a552044494976 a713101412360 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a136839168 a34496577536 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496577536) (by decide +kernel) (transport p5_23401 p4_1203 a131594 a34496577536 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a136839168 a137575792640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575792640 a140025274400 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a552044494976 a140025274400 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a136839168 a549892653056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892653056 a552044494976 (by decide +kernel) r12))

def a8714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false)}

def a134873088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false)}

def a134873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,1),false)}

def a134873600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,1),false)}

def a134875136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a134881280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,1),false)}

def a134905856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,1),false)}

def a671744000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((3,2),false)}

def a2282356736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((3,3),false)}

def a8724807680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,0),false)}

def a34494611456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494613670 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494653960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a137573826560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a138120142880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a549890686976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a713099446280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r19 : RobS (insert first (PHP 5 4)) 2 (↑a134873088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134873088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134873088 a134873090 (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134873088 a134873090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873090 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873096 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873120 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873216 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873600 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134875136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134875136 a34494613670 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494613670) (by decide +kernel) (transport p5_02143 p4_0231 a551911719530 a34494613670 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134881280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134881280 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134905856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134905856 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134873088 a134873088 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a134873088 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a552044494976 ((2,2),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a134873088 a138120142880 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a138120142880) (by decide +kernel) (transport p5_23014 p4_1032 a551911719530 a138120142880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134873088 a168427520 ((3,0),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a134873088 a134873088 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134873088 a671744000 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a671744000) (by decide +kernel) (transport p5_23014 p4_1023 a8714 a671744000 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a134873088 a2282356736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282356736 a552044494976 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a134873088 a8724807680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724807680 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a134873088 a34494611456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494611456) (by decide +kernel) (transport p5_23401 p4_1023 a131594 a34494611456 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134873088 a137573826560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573826560 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a134873088 a549890686976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890686976 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))

def a524810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,1),false)}

def a34209792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false)}

def a34209794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,0),false)}

def a34209920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false)}

def a34210304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,0),false)}

def a34211840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a34217984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,0),false)}

def a34242560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,0),false)}

def a571080704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,2),false)}

def a2181693440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,3),false)}

def a8624144384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624187650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a34393948160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,1),false)}

def a137473163264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a138019479584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a549790023680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,3),false)}

theorem r20 : RobS (insert first (PHP 5 4)) 2 (↑a34209792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34209792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34209792 a34209794 (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34209792 a34209794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209794 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a34209792 a34209800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209800 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a34209792 a34209824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209824 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a34209792 a34209920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209920 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a34209792 a34210304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34210304 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a34209792 a34211840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34211840 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a34209792 a34217984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34217984 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a34209792 a34242560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34242560 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a34209792 a34209792 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a34209792 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a551943831680 ((2,2),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a34209792 a138019479584 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34209792 a34209792 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34209792 a168427520 ((3,1),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a34209792 a571080704 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a571080704) (by decide +kernel) (transport p5_23014 p4_0123 a8714 a571080704 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a34209792 a2181693440 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181693440 a551943831680 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a34209792 a8624144384 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624144384 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a34209792 a34393948160 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393948160) (by decide +kernel) (transport p5_23401 p4_0123 a524810 a34393948160 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a34209792 a137473163264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473163264 a138019479584 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a138019479584) (by decide +kernel) (transport p5_23014 p4_0132 a551911719530 a138019479584 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34209792 a549790023680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549790023680 a551943831680 (by decide +kernel) r13))

def a2097674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,2),false)}

def a8590589952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false)}

def a8590589954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590589960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590589984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590590080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590590464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590592000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590598144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590622720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a9127460864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a10738073600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a42950328320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a146029543424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,2),false)}

def a146575859744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a558346403840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a560500211840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,0),false),((4,3),false)}

theorem r21 : RobS (insert first (PHP 5 4)) 2 (↑a8590589952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590589952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590589952 a8590589954 (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590589952 a8590589954 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8590589952 a8590589960 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589960 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8590589952 a8590589984 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589984 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8590589952 a8590590080 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590080 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8590589952 a8590590464 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590464 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8590589952 a8590592000 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590592000 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8590589952 a8590598144 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590598144 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8590589952 a8590622720 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590622720 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a560500211840 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551943831680 a560500211840 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a8590589952 a146575859744 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a146575859744) (by decide +kernel) (transport p5_24013 p4_0132 a551911719530 a146575859744 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8590589952 a8624144384 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624144384 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a8590589952 a8724807680 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724807680 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a8590589952 a9127460864 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a9127460864) (by decide +kernel) (transport p5_24301 p4_0123 a2097674 a9127460864 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8590589952 a10738073600 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10738073600 a560500211840 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551943831680 a560500211840 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a42950328320 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42950328320) (by decide +kernel) (transport p5_24013 p4_0123 a2570 a42950328320 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a8590589952 a146029543424 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029543424 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a8590589952 a558346403840 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346403840 a560500211840 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a551943831680 a560500211840 (by decide +kernel) (by decide +kernel) r13)))

def a8396810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false)}

def a137573302272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false)}

def a137573302274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573304320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573310464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573335040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137575399424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a137581690880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137606856704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a138110173184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720785920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a140024881184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a146163236864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148864369154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a171933040640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a687329116160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r22 : RobS (insert first (PHP 5 4)) 2 (↑a137573302272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573302272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573302272 a137573302274 (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a148864369154) (by decide +kernel) (transport p5_34012 p4_2310 a551911719530 a148864369154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573302272 a137573302274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a148864369154) (by decide +kernel) (transport p5_34012 p4_2310 a551911719530 a148864369154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573302280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302280 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a137573302304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302304 a140024881184 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551943831680 a140024881184 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a137573302400 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01342 p4_0312 first a10739515400 a137573302400 (by decide +kernel) (by decide +kernel) r4))
  · exact Or.inl (branch_weaken a137573302272 a137573302784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302784 a148864369154 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a148864369154) (by decide +kernel) (transport p5_34102 p4_2310 a551911719530 a148864369154 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573302272 a137573304320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573304320 a713099446280 (by decide +kernel) (learned_transport p5_10423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a137573310464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573310464 a140024881184 (by decide +kernel) (learned_transport p5_10324 p4_0132 first a551943831680 a140024881184 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a137573335040 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10342 p4_0312 first a10739515400 a137573335040 (by decide +kernel) (by decide +kernel) r4))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a137573826560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573826560 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a137575399424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575399424 a140024881184 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551943831680 a140024881184 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a137581690880 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137581690880) (by decide +kernel) (transport p5_23401 p4_0312 a8396810 a137581690880 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137573302272 a137606856704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606856704 a140024881184 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551943831680 a140024881184 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a138110173184 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a138110173184) (by decide +kernel) (transport p5_34201 p4_2103 a2097674 a138110173184 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573302272 a139720785920 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720785920 a140024881184 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551943831680 a140024881184 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a146163236864 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163236864 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a137573302272 a171933040640 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933040640) (by decide +kernel) (transport p5_43201 p4_1203 a2097674 a171933040640 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573302272 a137573302272 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302272 a687329116160 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687329116160 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))

def a139586961408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,2),false)}

def a139586961416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586963456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586969600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586994176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139587092480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139589058560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a139595350016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620515840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a139721179136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a140123832320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176896000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946699776 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a689342775296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,2),false),((4,3),false)}

def a689349230720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,2),false),((4,3),false)}

def a715246798856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r23 : RobS (insert first (PHP 5 4)) 2 (↑a139586961408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586961408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586961408 a139586961410 (by decide +kernel) r5)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586961408 a139586961410 ((0,0),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a139586961408 a139586961416 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961416 a715246798856 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a552044494976 a715246798856 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139586961440 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961440 a140025274400 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a552044494976 a140025274400 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139586961536 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961536 a689349230720 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552044494976 a689349230720 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139586961920 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586961410 a139586961920 (by decide +kernel) (by decide +kernel) r5))
  · exact Or.inl (branch_weaken a139586961408 a139586963456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586963456 a715246798856 (by decide +kernel) (learned_transport p5_10432 p4_0321 first a552044494976 a715246798856 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139586969600 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586969600 a140025274400 (by decide +kernel) (learned_transport p5_10324 p4_0132 first a552044494976 a140025274400 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139586994176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586994176 a689349230720 (by decide +kernel) (learned_transport p5_10243 p4_0213 first a552044494976 a689349230720 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139587092480 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139587092480 a689349230720 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552044494976 a689349230720 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a139589058560 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139589058560 a689349230720 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a552044494976 a689349230720 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139595350016 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a139595350016) (by decide +kernel) (transport p5_23401 p4_3120 a2097674 a139595350016 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a139586961408 a139620515840 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620515840 a140025274400 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a552044494976 a140025274400 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a139721179136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139721179136 a140025274400 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a552044494976 a140025274400 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a140123832320 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140123832320) (by decide +kernel) (transport p5_34201 p4_2310 a2097674 a140123832320 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a148176896000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176896000 a715246798856 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a552044494976 a715246798856 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a139586961408 a173946699776 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a173946699776) (by decide +kernel) (transport p5_42301 p4_1230 a2097674 a173946699776 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a689342775296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342775296 a715246798856 (by decide +kernel) (learned_transport p5_01432 p4_0321 first a552044494976 a715246798856 (by decide +kernel) (by decide +kernel) r12)))

def a549890162688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,3),false)}

def a549890162690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890163200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890164736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890170880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890195456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549892259840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549898551296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a549923717120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,3),false)}

def a550427033600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a551542751360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a552037646336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a558480097280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a561181229570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a584249901056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false),((4,3),false)}

theorem r24 : RobS (insert first (PHP 5 4)) 2 (↑a549890162688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890162688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890162688 a549890162690 (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a561181229570) (by decide +kernel) (transport p5_34012 p4_3120 a551911719530 a561181229570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890162688 a549890162690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a561181229570) (by decide +kernel) (transport p5_34012 p4_3120 a551911719530 a561181229570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162696 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549890162688 a549890162720 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a139586568200 a549890162720 (by decide +kernel) (by decide +kernel) r3))
  · exact Or.inl (branch_weaken a549890162688 a549890162816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162816 a552044494976 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a549890162688 a549890163200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890163200 a561181229570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a561181229570) (by decide +kernel) (transport p5_34102 p4_3120 a551911719530 a561181229570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890164736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890164736 a713099446280 (by decide +kernel) (learned_transport p5_10423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549890162688 a549890170880 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a139586568200 a549890170880 (by decide +kernel) (by decide +kernel) r3))
  · exact Or.inl (branch_weaken a549890162688 a549890195456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890195456 a552044494976 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162688 a549890686976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890686976 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549890162688 a549892259840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892259840 a552044494976 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a549890162688 a549898551296 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a549898551296) (by decide +kernel) (transport p5_24301 p4_3012 a2097674 a549898551296 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890162688 a549923717120 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923717120 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162688 a550427033600 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a550427033600) (by decide +kernel) (transport p5_32401 p4_1203 a8396810 a550427033600 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549890162688 a552037646336 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037646336 a552044494976 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a549890162688 a558480097280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558480097280 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549890162688 a584249901056 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584249901056) (by decide +kernel) (transport p5_43201 p4_1302 a2097674 a584249901056 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890162688 a687329116160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687329116160 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a549890162688 a549890162688 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2621448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false)}

def a2621450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((2,2),false)}

def a2621576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,2),false)}

def a2621960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false),((2,2),false)}

def a2623496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false)}

def a2629640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,2),false)}

def a2654216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,2),false)}

def a36175880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,0),false)}

def a539492360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,2),false)}

def a2150105096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,3),false)}

def a8592556040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,0),false)}

def a8634565130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a34362359816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,1),false)}

def a137441574920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,2),false)}

def a137978454170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a549758435336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,3),false)}

theorem r25 : RobS (insert first (PHP 5 4)) 2 (↑a2621448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2621448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621448 a2621450 (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621448 a2621450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a2621448 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a2621480 ((0,2),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a2621448 a2621576 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621576 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a2621960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621960 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a2623496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623496 a713101412360 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a552044494976 a713101412360 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a2621448 a2629640 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2629640 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a2654216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654216 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a551910277256 ((2,0),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a2621448 a2621448 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a2621448 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a8634565130 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8634565130) (by decide +kernel) (transport p5_20134 p4_1230 a551911719530 a8634565130 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2621448 a36175880 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175880 a8634565130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8634565130) (by decide +kernel) (transport p5_20134 p4_1230 a551911719530 a8634565130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a136839176 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839176 a34496620040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34496620040) (by decide +kernel) (transport p5_12043 p4_2031 a551911719530 a34496620040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a539492360 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a539492360) (by decide +kernel) (transport p5_20314 p4_1203 a524810 a539492360 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2621448 a2150105096 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105096 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a2621448 a8592556040 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556040 a8634565130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8634565130) (by decide +kernel) (transport p5_20134 p4_1230 a551911719530 a8634565130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a34362359816 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34362359816) (by decide +kernel) (transport p5_20413 p4_1203 a131594 a34362359816 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2621448 a137441574920 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574920 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a549758435336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435336 a551910277256 (by decide +kernel) r14))

def a655368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false)}

def a655400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((2,1),false)}

def a655496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((2,1),false)}

def a655880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((2,1),false)}

def a657416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false)}

def a663560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,1),false)}

def a688136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,1),false)}

def a537526280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,2),false)}

def a2148139016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,3),false)}

def a34360393736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,1),false)}

def a137439608840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,2),false)}

def a137985925160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a549756469256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,3),false)}

theorem r26 : RobS (insert first (PHP 5 4)) 2 (↑a655368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a655368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655368 a655370 (by decide +kernel) r2)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655368 a655370 ((0,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a655368 a655368 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a655400 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655400 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a655368 a655496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655496 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a655368 a655880 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655880 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a657416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a657416 a713099446280 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551943831680 a713099446280 (by decide +kernel) (by decide +kernel) r13)))
  · exact Or.inl (branch_weaken a655368 a663560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663560 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a688136 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688136 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a655368 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a655368 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a551910277256 ((2,2),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a655368 a137985925160 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655368 a34209800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209800 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a655368 a134873096 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873096 a34494653960 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494653960) (by decide +kernel) (transport p5_12043 p4_0231 a551911719530 a34494653960 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a537526280 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537526280) (by decide +kernel) (transport p5_20314 p4_1023 a2097674 a537526280 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a655368 a2148139016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139016 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a655368 a8590589960 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589960 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a655368 a34360393736 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360393736) (by decide +kernel) (transport p5_20413 p4_1023 a131594 a34360393736 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a655368 a137439608840 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608840 a137985925160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a137985925160) (by decide +kernel) (transport p5_20134 p4_1032 a551911719530 a137985925160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a549756469256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469256 a551910277256 (by decide +kernel) r14))

def a537395714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false)}

def a2149580808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false)}

def a2149580810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,3),false)}

def a2149580840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,3),false)}

def a2149580936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,3),false)}

def a2149581320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,3),false)}

def a2149582856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,3),false)}

def a2149589000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false)}

def a2149613576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,3),false)}

def a2149711880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false)}

def a2157969416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,3),false)}

def a2183135240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false)}

def a2283798536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a2686451720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a36509319176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a36652320776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139588534280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a140024750120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140125413530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a551905394696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,3),false)}

def a551913816170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r27 : RobS (insert first (PHP 5 4)) 2 (↑a2149580808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2149580808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2149580808 a2149580810 (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2149580808 a2149580810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580810 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a2149580840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580840 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149580936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580936 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03142 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149581320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2149582850 a2149581320 (by decide +kernel) (by decide +kernel) r7))
  · exact Or.inl (branch_weaken a2149580808 a2149582856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149582856 a36652320776 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a36652320776) (by decide +kernel) (transport p5_23014 p4_3021 a551911719530 a36652320776 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149589000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03142 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149613576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613576 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a2149711880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711880 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a2149580808 a2150105096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105096 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a2157969416 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a2157969416) (by decide +kernel) (transport p5_23014 p4_3210 a2097674 a2157969416 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2149580808 a2183135240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135240 a140024750120 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551910277256 a140024750120 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a2149580808 a2283798536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798536 a140024750120 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551910277256 a140024750120 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a2149580808 a2686451720 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2686451720) (by decide +kernel) (transport p5_32014 p4_2310 a2097674 a2686451720 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2149580808 a2149580808 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2149580808 a10739515400 ((4,0),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a2149580808 a36509319176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36509319176) (by decide +kernel) (transport p5_04231 p4_1230 a537395714 a36509319176 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2149580808 a139588534280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534280 a140125413530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03142 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2149580808 a551905394696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394696 a551913816170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551913816170) (by decide +kernel) (transport p5_02143 p4_2013 a551911719530 a551913816170 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2147614728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false)}

def a2147614730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,3),false)}

def a2147614760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,3),false)}

def a2147614856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,3),false)}

def a2147615240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,3),false)}

def a2147616776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,3),false)}

def a2147647496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,3),false)}

def a2156003336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,3),false)}

def a2181169160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,3),false)}

def a2281832456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,3),false)}

def a2684485640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false)}

def a10737549320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,0),false)}

def a10771104425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a11425415690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a36507353096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,1),false)}

def a37145413640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a551903428616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,3),false)}

def a551911850090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r28 : RobS (insert first (PHP 5 4)) 2 (↑a2147614728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147614728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614728 a2147614730 (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614728 a2147614730 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614730 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a2147614760 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614760 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2147614856 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614856 a10771104425 (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8624145065 a10771104425 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147614728 a2147615240 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615240 a10771104425 (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8624145065 a10771104425 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147614728 a2147616776 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147616776 a37145413640 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145413640) (by decide +kernel) (transport p5_32014 p4_0321 a551911719530 a37145413640 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2147622920 ((1,2),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a2147614728 a2147647496 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647496 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a2148139016 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139016 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a2147614728 a2149711880 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711880 a551910277256 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a2147614728 a2156003336 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a2156003336) (by decide +kernel) (transport p5_23014 p4_3012 a2097674 a2156003336 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2147614728 a2181169160 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169160 a10771104425 (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8624145065 a10771104425 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147614728 a2281832456 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832456 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1320 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614728 a2684485640 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a2684485640) (by decide +kernel) (transport p5_32014 p4_2301 a8396810 a2684485640 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a2147614728 a2147614728 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614728 a10737549320 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549320 a10771104425 (by decide +kernel) (learned_transport p5_01342 p4_0312 first a8624145065 a10771104425 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147614728 a36507353096 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a36507353096) (by decide +kernel) (transport p5_04231 p4_1032 a537395714 a36507353096 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a2147614728 a139586568200 ((4,2),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2147614728 a551903428616 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428616 a551911850090 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551911850090) (by decide +kernel) (transport p5_02134 p4_0123 a551911719530 a551911850090 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a524328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false)}

def a524840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,1),false)}

def a526376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false)}

def a532520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,1),false)}

def a557096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false)}

def a8912936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,3),false)}

def a34078760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,0),false)}

def a134742056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,1),false)}

def a537395240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,2),false)}

def a2148007976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,3),false)}

def a8590458920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,0),false)}

def a34360262696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,1),false)}

def a34494522920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a137439477800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,2),false)}

def a549756338216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,3),false)}

def a551912243306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a713099315240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r29 : RobS (insert first (PHP 5 4)) 2 (↑a524328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524328 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524328 a551912243306 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a524328 a524328 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a524328 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a8624145065 ((0,3),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a524328 a524840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524840 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10423 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a526376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a713099315240 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277256 a713099315240 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a524328 a532520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532520 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10423 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a557096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557096 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10423 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a655400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655400 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a524328 a524328 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524328 a2621480 ((2,2),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a524328 a8912936 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8912936) (by decide +kernel) (transport p5_02134 p4_1230 a8714 a8912936 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a524328 a34078760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078760 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a524328 a134742056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10423 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a537395240 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537395240) (by decide +kernel) (transport p5_02314 p4_1203 a524810 a537395240 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a524328 a2148007976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007976 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524328 a8590458920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458920 a8624145065 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a524328 a34360262696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360262696) (by decide +kernel) (transport p5_02413 p4_1203 a131594 a34360262696 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a524328 a137439477800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477800 a713099315240 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277256 a713099315240 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a524328 a549756338216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338216 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134217768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false)}

def a134218280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((3,1),false)}

def a134219816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,1),false)}

def a134225960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,1),false)}

def a134250536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,1),false)}

def a134348840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,1),false)}

def a136314920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,1),false)}

def a142606376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,1),false)}

def a167772200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((3,1),false)}

def a671088680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false)}

def a2281701416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,3),false)}

def a8724152360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,0),false)}

def a8757838505 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),false)}

def a34493956136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,1),false)}

def a137573171240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,2),false)}

def a549890031656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,3),false)}

def a552045936746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

theorem r30 : RobS (insert first (PHP 5 4)) 2 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217768 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217768 a552045936746 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a8757838505 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8624145065 a8757838505 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a134217768 a134218280 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218280 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10423 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134219816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a713099315240 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277256 a713099315240 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a134217768 a134225960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225960 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10423 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134250536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250536 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10423 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134348840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348840 a8757838505 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8624145065 a8757838505 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a134742056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10423 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a136314920 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314920 a140024750120 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551910277256 a140024750120 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a134217768 a142606376 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a142606376) (by decide +kernel) (transport p5_03214 p4_1230 a2097674 a142606376 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a134217768 a167772200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8624145065 a8757838505 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a134217768 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a671088680 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a671088680) (by decide +kernel) (transport p5_03124 p4_1203 a2570 a671088680 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a134217768 a2281701416 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701416 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a8724152360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152360 a8757838505 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a8624145065 a8757838505 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a34493956136 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493956136) (by decide +kernel) (transport p5_03412 p4_1203 a131594 a34493956136 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134217768 a137573171240 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171240 a140024750120 (by decide +kernel) (learned_transport p5_01324 p4_0132 first a551910277256 a140024750120 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a134217768 a549890031656 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031656 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a524298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false)}

def a526346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false)}

def a532490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,1),false)}

def a557066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,1),false)}

def a8912906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((2,3),false)}

def a34078730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,0),false)}

def a134742026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,1),false)}

def a537395210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,2),false)}

def a2148007946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,3),false)}

def a8590458890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,0),false)}

def a34360262666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,1),false)}

def a34494522890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a37145282570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a137439477770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,2),false)}

def a549756338186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,3),false)}

def a713099315210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r31 : RobS (insert first (PHP 5 4)) 2 (↑a524298 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524298 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524298 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524298 a524298 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a524298 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a551912243306 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a524298 a137978454170 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a524298 a524810 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10423 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a526346 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526346 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a524298 a532490 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532490 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10423 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a557066 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557066 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10432 p4_0321 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a655370 ((2,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a524298 a524298 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524298 a2621450 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a8912906 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a8912906) (by decide +kernel) (transport p5_02134 p4_1032 a8714 a8912906 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a524298 a34078730 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30142 p4_0321 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a134742026 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742026 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10423 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a537395210 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a537395210) (by decide +kernel) (transport p5_02314 p4_1023 a2097674 a537395210 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a524298 a2148007946 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007946 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a8590458890 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a713099315210 (by decide +kernel) (learned_transport p5_01423 p4_0231 first a551910277250 a713099315210 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a524298 a34360262666 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360262666) (by decide +kernel) (transport p5_02413 p4_1023 a131594 a34360262666 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a524298 a137439477770 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477770 a137978454170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 1 (↑a137978454170) (by decide +kernel) (transport p5_02134 p4_1032 a551911719530 a137978454170 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a524298 a549756338186 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338186 a551912243306 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),false)) (by decide +kernel) 1 (↑a551912243306) (by decide +kernel) (transport p5_02134 p4_1023 a551911719530 a551912243306 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r31

end RUPResearch.KernelDominance9
