import KernelDominance5Node0

namespace RUPResearch.KernelDominance5

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a551911719530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911850602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912243818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913816682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a552448590442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a560501654122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a586271457898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586406209130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689350673002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r16 : RobS (insert first (PHP 5 4)) 1 (↑a551911719530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911719530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911719530 a689889647210 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,1),true) ((4,1),true) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719530 a551911719530 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a689889647210 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889647210) ((3,1),true) ((4,1),true) RUPResearch.KernelBase.good689889647210 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586406209130 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((3,2),true) ((4,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911850602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911850602) ((3,1),true) ((3,2),true) RUPResearch.KernelBase.good551911850602 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551912243818 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912243818) ((3,1),true) ((3,2),true) RUPResearch.KernelBase.good551912243818 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551913816682 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913816682) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u551912243818 a551913816682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551945273962 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a552045937258 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a552448590442 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448590442) ((3,1),true) ((4,1),true) (good_php_transport p5_01324 p4_0213 RUPResearch.KernelBase.u551912243818 a552448590442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a560501654122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586271457898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271457898) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551912243818 a586271457898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a689350673002 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350673002) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u551912243818 a689350673002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8623622825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false)}

def a8624147113 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8625719977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8632011433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a9160493737 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a10771106473 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a42983361193 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a146062576297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146601581225 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a558379436713 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

theorem r17 : RobS (insert first (PHP 5 4)) 1 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623622825 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623622825 a560535333545 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,1),true) ((3,2),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623622825 a8623622825 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a560535333545 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535333545) ((3,1),true) ((3,2),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535333545 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146601581225 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((3,1),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8624147113 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8625719977 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625719977) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551912243818 a8625719977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8632011433 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632011433) ((3,1),true) ((3,2),true) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u551912243818 a8632011433 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a8757840553 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757840553) ((3,2),true) ((3,3),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551911850602 a8757840553 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a9160493737 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160493737) ((3,1),true) ((3,3),true) (good_php_transport p5_01324 p4_1230 RUPResearch.KernelBase.u551912243818 a9160493737 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a10771106473 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((3,1),true) ((3,2),true) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a8623622825 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623622825 a42983361193 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983361193) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551911850602 a42983361193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a146062576297 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062576297) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1230 RUPResearch.KernelBase.u551912243818 a146062576297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623622825 a558379436713 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379436713) ((3,1),true) ((3,2),true) (good_php_transport p5_01423 p4_1320 RUPResearch.KernelBase.u551912243818 a558379436713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a35030827008 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,1),false)}

def a35030827010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030827016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030827040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030827136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030827520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030829056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030835200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030859776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030958080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,1),false)}

def a35031351296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35031353510 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35031393800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35032924160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a35039215616 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35041708040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a43620761600 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a584786640896 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a585902358656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

def a662098157600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r18 : RobS (insert first (PHP 5 4)) 2 (↑a35030827008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35030827008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35030827008 a35030827010 (by decide +kernel) (cube_mono a35030827010 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35030827008 a35030827010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827010 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35030827016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827016 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a552045936746 a35031393800 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35030827040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827040 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35030827136 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827136 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35030827520 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827520 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a552045936746 a35031393800 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35030829056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030829056 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35030835200 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030835200 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a552045936746 a35031393800 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35030859776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030859776 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a552045936746 a35031393800 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35030958080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030958080 a35041708040 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a552045936746 a35041708040 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35031351296 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35031351296 a35031353510 (by decide +kernel) (learned_transport p5_02134 p4_0231 first a552045936746 a35031353510 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35032924160 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35032924160 a35041708040 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a552045936746 a35041708040 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a35039215616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35039215616 a35041708040 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a552045936746 a35041708040 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a35030827008 a585902358656 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a35030827008 a35030827008 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35030827008 a35030827008 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35030827008 a45785154050 ((3,3),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a35030827008 a43620761600 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43620761600 a662098157600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a662098157600) (by decide +kernel) (transport p5_43012 p4_1032 a551911719530 a662098157600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35030827008 a35030827008 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35030827008 a172469780480 ((4,2),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a35030827008 a584786640896 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584786640896 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34527510528 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false)}

def a34527510530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527510536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527510560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527510656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527511040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527512576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527518720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527543296 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34527641600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528034816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528037030 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528077320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a34529607680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,1),false)}

def a34535899136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34538391560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a171966464000 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a174384488480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a584283324416 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false),((4,3),false)}

theorem r19 : RobS (insert first (PHP 5 4)) 2 (↑a34527510528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34527510528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34527510528 a34527510530 (by decide +kernel) (cube_mono a34527510530 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34527510528 a34527510530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510530 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527510536 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510536 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527510560 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510560 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527510656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510656 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0321 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527511040 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527511040 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527512576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527512576 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527518720 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527518720 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527543296 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527543296 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0321 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527641600 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527641600 a34538391560 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551945273450 a34538391560 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34528034816 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34528034816 a34528037030 (by decide +kernel) (learned_transport p5_02134 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34529607680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34529607680 a34538391560 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551945273450 a34538391560 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34535899136 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34535899136 a34538391560 (by decide +kernel) (learned_transport p5_20134 p4_0321 first a551945273450 a34538391560 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a34527510528 a34527510528 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34527510528 a34527510528 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34527510528 a585902358656 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34527510528 a174384488480 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34527510528 a43117445120 ((4,0),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a34527510528 a34527510528 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34527510528 a171966464000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171966464000 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34527510528 a584283324416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584283324416 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a8768782850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a146196660224 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148614684704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a558513520640 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a560132554880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

theorem r20 : RobS (insert first (PHP 5 4)) 2 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8757706752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8757706752 a8757706754 (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r12)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8757706752 a8757706754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8757706752 a8757706760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8757706752 a8757706784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706784 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8757706752 a8757706880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706880 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8757706752 a8757707264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757707264 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8757706752 a8757708800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757708800 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8757706752 a8757714944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757714944 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8757706752 a8757739520 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757739520 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0132 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8757706752 a8757837824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757837824 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a8757706752 a8758231040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8758231040 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8757838505 a8768782850 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8757706752 a8759803904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8759803904 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8757838505 a8768782850 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8757706752 a8766095360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8766095360 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_0132 first a8757838505 a8768782850 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a560132554880 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a148614684704 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8757706752 a8757706752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8757706752 a43117445120 ((4,1),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a8757706752 a146196660224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146196660224 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8757706752 a558513520640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a671088648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false)}

def a671088650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,2),false)}

def a671088776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,2),false)}

def a671089160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false),((3,2),false)}

def a671090696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false),((3,2),false)}

def a671096840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,2),false)}

def a671121416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,2),false)}

def a671219720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,2),false)}

def a671612936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false),((3,2),false)}

def a673185800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a679477256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261023240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,0),false)}

def a138110042120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112147610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a550426902536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,3),false)}

def a551542620296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r21 : RobS (insert first (PHP 5 4)) 2 (↑a671088648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a671088648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088648 a671088650 (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088648 a671088650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a671088648 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a671088680 ((0,2),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a671088648 a671088776 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088776 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a671089160 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671089160 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a552045936746 a35031393800 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a671090696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090696 a35041708040 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a552045936746 a35041708040 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a671096840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671096840 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a671121416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121416 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a552045936746 a35031393800 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a671219720 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219720 a35041708040 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a552045936746 a35041708040 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a671612936 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612936 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a552045936746 a35031393800 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a673185800 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185800 a138112147610 (by decide +kernel) (learned_transport p5_02134 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a679477256 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477256 a35041708040 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a552045936746 a35041708040 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a551542620296 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a671088648 a671088648 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a671088648 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088648 a11425415690 ((3,3),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a671088648 a9261023240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023240 a11425415690 (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a671088648 a35030827016 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827016 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a552045936746 a35031393800 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a138110042120 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042120 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a671088648 a550426902536 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902536 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a167772168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false)}

def a167772200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((3,1),false)}

def a167772296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((3,1),false)}

def a167772680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,1),false)}

def a167903240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a168296456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a169869320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a137606725640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a140024750120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a549923586056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r22 : RobS (insert first (PHP 5 4)) 2 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772168 a167772170 (by decide +kernel) r3)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772168 a167772170 ((0,0),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a167772168 a167772296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a167772168 a167772680 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772680 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a167774216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774216 a34538391560 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551945273450 a34538391560 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a167780360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a167804936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804936 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0321 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a167903240 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903240 a34538391560 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551945273450 a34538391560 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a168296456 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296456 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a169869320 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869320 a34538391560 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551945273450 a34538391560 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a176160776 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160776 a34538391560 (by decide +kernel) (learned_transport p5_20134 p4_0321 first a551945273450 a34538391560 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a167772168 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772168 a551542620296 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a140024750120 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772168 a8757706760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706760 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a167772168 a34527510536 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510536 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772168 a137606725640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725640 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772168 a549923586056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586056 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a550292684808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,3),false)}

def a550292684810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,3),false)}

def a550292684840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,3),false)}

def a550292684936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((4,3),false)}

def a550292685320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false),((4,3),false)}

def a550292686856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292693000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((4,3),false)}

def a550292717576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,3),false)}

def a550292815880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550293209096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550294781960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301073416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326239240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a552440168456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a552448589930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a558882619400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652423176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a586901096456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a661963939880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a687731638280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a687733743770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r23 : RobS (insert first (PHP 5 4)) 2 (↑a550292684808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550292684808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292684808 a550292684810 (by decide +kernel) (cube_mono a550292684810 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r10)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292684808 a550292684810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684810 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684808 a550292684840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684840 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a550292684936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684936 a687733743770 (by decide +kernel) (learned_transport p5_01243 p4_0312 first a552045936746 a687733743770 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a550292685320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550292686850 a550292685320 (by decide +kernel) (by decide +kernel) r5))
  · exact Or.inl (branch_weaken a550292684808 a550292686856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292686856 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292693000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292693000 a687733743770 (by decide +kernel) (learned_transport p5_01243 p4_0312 first a552045936746 a687733743770 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a550292717576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717576 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a550292815880 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a550292686850 a550292815880 (by decide +kernel) (by decide +kernel) r5))
  · exact Or.inl (branch_weaken a550292684808 a550293209096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209096 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34021 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550294781960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781960 a687733743770 (by decide +kernel) (learned_transport p5_02143 p4_0312 first a552045936746 a687733743770 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a550301073416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073416 a552448589930 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a550326239240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239240 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550426902536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902536 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684808 a552440168456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168456 a552448589930 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a552045936746 a552448589930 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a558882619400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619400 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a584652423176 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423176 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a687731638280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638280 a687733743770 (by decide +kernel) (learned_transport p5_01243 p4_0312 first a552045936746 a687733743770 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137472507912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,2),false)}

def a137472507914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,2),false)}

def a137472507944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((4,2),false)}

def a137472508040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((4,2),false)}

def a137472508424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((4,2),false)}

def a137472509960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((4,2),false)}

def a137472516104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false)}

def a137472540680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472638984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((4,2),false)}

def a137473032200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137474605064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,2),false)}

def a137480896520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a138009378824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011484314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a139619991560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a146062442504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062574249 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a171832246280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false),((4,2),false)}

def a687228321800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,2),false),((4,3),false)}

def a713132869640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a725883159050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r24 : RobS (insert first (PHP 5 4)) 2 (↑a137472507912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137472507912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472507912 a137472507914 (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472507912 a137472507914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a137472507944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507944 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137472507912 a137472508040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508040 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a137472507912 a137472508424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508424 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137472507912 a137472509960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472509960 a713132869640 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713132869640) (by decide +kernel) (transport p5_43012 p4_0231 a551911719530 a713132869640 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a137472516104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516104 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a137472507912 a137472540680 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a549789376520 a137472540680 (by decide +kernel) (by decide +kernel) r4))
  · exact Or.inl (branch_weaken a137472507912 a137472638984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638984 a146062574249 (by decide +kernel) (learned_transport p5_02143 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137472507912 a137473032200 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032200 a713132869640 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713132869640) (by decide +kernel) (transport p5_43021 p4_0231 a551911719530 a713132869640 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a137474605064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605064 a138011484314 (by decide +kernel) (learned_transport p5_02134 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a137472507912 a137480896520 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a549789376520 a137480896520 (by decide +kernel) (by decide +kernel) r4))
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a137606725640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725640 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a138009378824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378824 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a137472507912 a139619991560 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991560 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a146062442504 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442504 a146062574249 (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8757838505 a146062574249 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137472507912 a171832246280 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246280 a725883159050 (by decide +kernel) (learned_transport p5_01243 p4_0123 first a11425415690 a725883159050 (by decide +kernel) (by decide +kernel) r9)))
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a687228321800 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321800 a725883159050 (by decide +kernel) (learned_transport p5_01243 p4_0123 first a11425415690 a725883159050 (by decide +kernel) (by decide +kernel) r9)))

def a167772162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false)}

def a167772194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,1),false)}

def a167772290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,1),false)}

def a167772674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,1),false)}

def a167903234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,0),false),((3,1),false)}

def a168296450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a169869314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,1),false)}

def a137606725634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a140024750114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a549923586050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,3),false)}

def a551542620290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r25 : RobS (insert first (PHP 5 4)) 2 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772162 a167772170 (by decide +kernel) r3)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772162 a167772162 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772170 ((0,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a167772162 a167772194 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772194 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772162 a167772290 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0321 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772162 a167772674 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772674 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8757838505 a8768782850 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a167772162 a167774210 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774210 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772162 a167780354 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780354 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167804930 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167903234 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a167772162 a168296450 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) (learned_transport p5_02134 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772162 a169869314 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869314 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30214 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a176160770 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160770 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30214 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a551542620290 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772162 a140024750114 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772162 a8757706754 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a167772162 a34527510530 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510530 a34528037030 (by decide +kernel) (learned_transport p5_01234 p4_0231 first a551945273450 a34528037030 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a167772162 a137606725634 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725634 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a549923586050 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137573171202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false)}

def a137573171210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,2),false)}

def a137573171234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,2),false)}

def a137573171330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,2),false)}

def a137573171714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false),((4,2),false)}

def a137573173250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,2),false)}

def a137573179394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,2),false)}

def a137573203970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573302274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573695490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575268354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a137581559810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a138110042114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720654850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a146163105794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148864369154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a171932909570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933436070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a687328985090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false),((4,3),false)}

def a713099315210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r26 : RobS (insert first (PHP 5 4)) 2 (↑a137573171202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573171202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171202 a137573171210 (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a137573171210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a137573171234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171234 a171933436070 (by decide +kernel) (learned_transport p5_01243 p4_0231 first a552045936746 a171933436070 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a137573171330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a137573171714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171714 a148864369154 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a45785154050 a148864369154 (by decide +kernel) (by decide +kernel) r8)))
  · exact Or.inl (branch_weaken a137573171202 a137573173250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173250 a171933436070 (by decide +kernel) (learned_transport p5_01243 p4_0231 first a552045936746 a171933436070 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a137573179394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179394 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a137573203970 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a550292686850 a137573203970 (by decide +kernel) (by decide +kernel) r5))
  · exact Or.inl (branch_weaken a137573171202 a137573302274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a45785154050 a148864369154 (by decide +kernel) (by decide +kernel) r8)))
  · exact Or.inl (branch_weaken a137573171202 a137573695490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695490 a171933436070 (by decide +kernel) (learned_transport p5_02143 p4_0231 first a552045936746 a171933436070 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a137575268354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268354 a138112147610 (by decide +kernel) (learned_transport p5_02134 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a137581559810 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0312 first a550292686850 a137581559810 (by decide +kernel) (by decide +kernel) r5))
  · exact Or.inl (branch_weaken a137573171202 a137606725634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725634 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a138110042114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042114 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a139720654850 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654850 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a146163105794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105794 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a171932909570 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909570 a171933436070 (by decide +kernel) (learned_transport p5_01243 p4_0231 first a552045936746 a171933436070 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a687328985090 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985090 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134217768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false)}

def a134218280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((3,1),false)}

def a134219816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,1),false)}

def a134225960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,1),false)}

def a134250536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,1),false)}

def a134348840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,1),false)}

def a134742056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,1),false)}

def a136314920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,1),false)}

def a142606376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,1),false)}

def a2281701416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,3),false)}

def a8724152360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,0),false)}

def a34493956136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,1),false)}

def a34494522920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137573171240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,2),false)}

def a549890031656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,3),false)}

theorem r27 : RobS (insert first (PHP 5 4)) 2 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217768 a552045936746 (by decide +kernel) r10)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217768 a552045936746 ((0,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a8757838505 ((0,3),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a134217768 a134218280 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218280 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911721066 a34494522920 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a134219816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911721066 a34504837160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a134225960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225960 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911721066 a34494522920 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a134250536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250536 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911721066 a34494522920 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a134348840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348840 a34504837160 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911721066 a34504837160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a134742056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911721066 a34494522920 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a136314920 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314920 a34504837160 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911721066 a34504837160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a142606376 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606376 a34504837160 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911721066 a34504837160 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a167772200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a134217768 a134217768 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a671088680 ((3,2),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a134217768 a2281701416 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701416 a552045936746 (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a134217768 a8724152360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152360 a8757838505 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a134217768 a34493956136 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956136 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911721066 a34494522920 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134217768 a137573171240 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a549890031656 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031656 a552045936746 (by decide +kernel) r10))

def a134217738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false)}

def a134218250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,1),false)}

def a134219786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,1),false)}

def a134225930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,1),false)}

def a134250506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,1),false)}

def a134348810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,1),false)}

def a134742026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,1),false)}

def a136314890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,1),false)}

def a142606346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,1),false)}

def a2281701386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((3,3),false)}

def a8724152330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,0),false)}

def a34493956106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,1),false)}

def a34494522890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a549890031626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,3),false)}

theorem r28 : RobS (insert first (PHP 5 4)) 2 (↑a134217738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217738 a552045936746 (by decide +kernel) r10)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217738 a134217738 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a134217738 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a552045936746 ((0,2),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a134217738 a138112147610 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a134217738 a134218250 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719530 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a134219786 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a134225930 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225930 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719530 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a134250506 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250506 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0321 first a551911719530 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a134348810 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348810 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a134742026 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742026 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719530 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a136314890 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314890 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0231 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a142606346 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606346 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0321 first a551911719530 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a167772170 ((3,0),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a134217738 a134217738 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a671088650 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a134217738 a2281701386 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a134217738 a8724152330 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a34493956106 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956106 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551911719530 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134217738 a137573171210 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a552045936746 a138112147610 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a134217738 a549890031626 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) r10))

def a33554442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false)}

def a33554954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,0),false)}

def a33556490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,0),false)}

def a33562634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false)}

def a33587210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,0),false)}

def a33685514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,0),false)}

def a34078730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,0),false)}

def a35651594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false)}

def a41943050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,0),false)}

def a570425354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,2),false)}

def a2181038090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,3),false)}

def a8623489034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,0),false)}

def a8623663370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8634565130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a34393292810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,1),false)}

def a37145282570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a549789368330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,3),false)}

theorem r29 : RobS (insert first (PHP 5 4)) 2 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554442 a551945273450 (by decide +kernel) r11)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a551945273450 ((0,2),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a33554442 a138011484314 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a33554442 a33554954 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33554442 a33556490 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a33562634 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33554442 a33587210 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a33554442 a33685514 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33554442 a34078730 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30214 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a35651594 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) (learned_transport p5_02134 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33554442 a41943050 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a33554442 a33554442 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a167772170 ((3,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a33554442 a570425354 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33554442 a2181038090 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038090 a551945273450 (by decide +kernel) r11))
  · exact Or.inl (branch_weaken a33554442 a8623489034 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33554442 a34393292810 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292810 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,1),true)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a137472507914 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33554442 a549789368330 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) r11))

def a2147491848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false)}

def a2147491850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,3),false)}

def a2147491880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,3),false)}

def a2147491976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,3),false)}

def a2147492360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,3),false)}

def a2147493896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,3),false)}

def a2147524616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,3),false)}

def a2147622920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false)}

def a2148016136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,3),false)}

def a2149589000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false)}

def a2155880456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,3),false)}

def a2181046280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,3),false)}

def a2281709576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false),((3,3),false)}

def a2684362760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((3,3),false)}

def a10737426440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,0),false)}

def a36507230216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,1),false)}

def a36642006536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a139586445320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,2),false)}

def a140125413530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a551903305736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,3),false),((4,3),false)}

def a551911713416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

def a551911727210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r30 : RobS (insert first (PHP 5 4)) 2 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147491848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147491848 a2147491850 (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147491848 a2147491850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491850 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147491880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491880 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147491848 a2147491976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491976 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147491848 a2147492360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147492360 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147491848 a2147493896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147493896 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a2147524616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147524616 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147491848 a2147622920 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2149582850 a2147622920 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a2147491848 a2148016136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148016136 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0321 first a552045936746 a36642006536 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a2147491848 a2149589000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149589000 a140125413530 (by decide +kernel) (learned_transport p5_01234 p4_0312 first a552045936746 a140125413530 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a2147491848 a2155880456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880456 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a2147491848 a2181046280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147491848 a2281709576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709576 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0321 first a552045936746 a36642006536 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a2147491848 a2684362760 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362760 a140125413530 (by decide +kernel) (learned_transport p5_01234 p4_0312 first a552045936746 a140125413530 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a2147491848 a2147491848 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147491848 a10737426440 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0123 first a549789376520 a10737426440 (by decide +kernel) (by decide +kernel) r4))
  · exact Or.inl (branch_weaken a2147491848 a36507230216 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507230216 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0321 first a552045936746 a36642006536 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a2147491848 a139586445320 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445320 a140125413530 (by decide +kernel) (learned_transport p5_01234 p4_0312 first a552045936746 a140125413530 (by decide +kernel) (by decide +kernel) r10)))
  · exact Or.inl (branch_weaken a2147491848 a551903305736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305736 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r15)))

def a33562632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false)}

def a33562664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,0),false)}

def a33562760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,0),false)}

def a33563144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((3,0),false)}

def a33564680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((3,0),false)}

def a33595400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false)}

def a33693704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,0),false)}

def a34086920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((3,0),false)}

def a35659784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false)}

def a570433544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((3,2),false)}

def a8623497224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,0),false)}

def a8623628969 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((4,0),false)}

def a34393301000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,1),false)}

theorem r31 : RobS (insert first (PHP 5 4)) 2 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33562632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33562632 a33562634 (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33562632 a33562634 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33562664 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562664 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33562632 a33562760 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562760 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a33563144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33563144 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a33564680 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33564680 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33562632 a33562632 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a33595400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33595400 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a33693704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33562632 a34086920 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086920 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a35659784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659784 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a41951240 ((2,3),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a33562632 a33562632 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33562632 a167780360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780360 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a570433544 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433544 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a2181046280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046280 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33562632 a8623497224 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497224 a8623628969 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8623622825 a8623628969 (by decide +kernel) (by decide +kernel) r17)))
  · exact Or.inl (branch_weaken a33562632 a34393301000 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393301000 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0231 first a551945273450 a34528077320 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a137472516104 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516104 a138011484314 (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551945273450 a138011484314 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a33562632 a549789376520 ((4,3),false) (by decide +kernel) (by decide +kernel) r4)

#print axioms r31

end RUPResearch.KernelDominance5
