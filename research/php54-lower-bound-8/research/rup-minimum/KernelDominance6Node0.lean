import KernelDominance6Data

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a689879121920 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879121922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879121928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879121952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879122048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879122432 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879123968 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879130112 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879154688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879252992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689879646208 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689881219072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a689883349120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),true),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

def a715800578570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r0 : RobS (insert first (PHP 5 4)) 1 (↑a689879121920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a689879121920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a689879121920 a689879121922 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879121922) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u2099722 a689879121922 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a689879121920 a689879121922 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879121922) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u2099722 a689879121922 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879121928 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879121928) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2310 RUPResearch.KernelBase.u2099722 a689879121928 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879121952 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879121952) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u133642 a689879121952 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879122048 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879122048) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_3201 RUPResearch.KernelBase.u133642 a689879122048 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879122432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879122432) ((2,3),true) ((4,1),true) (good_php_transport p5_34102 p4_2301 RUPResearch.KernelBase.u2099722 a689879122432 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879123968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879123968) ((2,3),true) ((4,1),true) (good_php_transport p5_34102 p4_2310 RUPResearch.KernelBase.u2099722 a689879123968 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879130112 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879130112) ((2,3),true) ((4,1),true) (good_php_transport p5_34102 p4_2301 RUPResearch.KernelBase.u133642 a689879130112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879154688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879154688) ((2,3),true) ((4,1),true) (good_php_transport p5_34102 p4_3201 RUPResearch.KernelBase.u133642 a689879154688 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879252992 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879252992) ((2,3),true) ((4,1),true) (good_php_transport p5_34201 p4_2301 RUPResearch.KernelBase.u2099722 a689879252992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879646208 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879646208) ((2,3),true) ((4,1),true) (good_php_transport p5_34201 p4_2310 RUPResearch.KernelBase.u2099722 a689879646208 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689881219072 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689881219072) ((2,3),true) ((4,1),true) (good_php_transport p5_34201 p4_2301 RUPResearch.KernelBase.u133642 a689881219072 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inr (branch_weaken a689879121920 a689883349120 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689883349120) ((2,3),true) ((2,3),true) good689883349120 (by decide +kernel)))
  · exact Or.inr (branch_weaken a689879121920 a715800578570 ((3,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715800578570) ((4,1),true) ((4,1),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u689889647210 a715800578570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a715800578570 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715800578570) ((4,1),true) ((4,1),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u689889647210 a715800578570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879121920 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689879121920 a689879121920 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689879121920 a715800578570 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715800578570) ((4,1),true) ((4,1),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u689889647210 a715800578570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a689879121920 a715800578570 ((4,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715800578570) ((4,1),true) ((4,1),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u689889647210 a715800578570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879121920 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689879121920 a689879121920 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a586397253632 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397253634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397253640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397253664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397253760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397254144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397255680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397261824 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397286400 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397384704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586397777920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586399350784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586405642240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a664262550050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a728435401250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r1 : RobS (insert first (PHP 5 4)) 1 (↑a586397253632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a586397253632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a586397253632 a586397253634 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397253634) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u2099722 a586397253634 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a586397253632 a586397253634 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397253634) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u2099722 a586397253634 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397253640 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397253640) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u133642 a586397253640 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397253664 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397253664) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_1320 RUPResearch.KernelBase.u2099722 a586397253664 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397253760 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397253760) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_3102 RUPResearch.KernelBase.u133642 a586397253760 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397254144 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397254144) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_1302 RUPResearch.KernelBase.u2099722 a586397254144 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397255680 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397255680) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_1302 RUPResearch.KernelBase.u133642 a586397255680 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397261824 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397261824) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_1320 RUPResearch.KernelBase.u2099722 a586397261824 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397286400 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397286400) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_3102 RUPResearch.KernelBase.u133642 a586397286400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397384704 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397384704) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_1302 RUPResearch.KernelBase.u2099722 a586397384704 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397777920 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586397777920) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_1302 RUPResearch.KernelBase.u133642 a586397777920 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586399350784 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586399350784) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_1320 RUPResearch.KernelBase.u2099722 a586399350784 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586405642240 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586405642240) ((3,2),true) ((4,2),true) (good_php_transport p5_34201 p4_3102 RUPResearch.KernelBase.u133642 a586405642240 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a728435401250 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728435401250) ((3,2),true) ((3,2),true) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u689889647210 a728435401250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397253632 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586397253632 a664262550050 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664262550050) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_1302 RUPResearch.KernelBase.u689889647210 a664262550050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397253632 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586397253632 a664262550050 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664262550050) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_1302 RUPResearch.KernelBase.u689889647210 a664262550050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397253632 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a586397253632 a728435401250 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728435401250) ((3,2),true) ((3,2),true) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u689889647210 a728435401250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a586397253632 a586397253632 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a560526786560 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526786562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526786568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526786592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526786688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526787072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526788608 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526794752 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526819328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560526917632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560527310848 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560528883712 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560535175168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a664212613160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a715550894120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r2 : RobS (insert first (PHP 5 4)) 1 (↑a560526786560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a560526786560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560526786560 a560526786562 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786562) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u133642 a560526786562 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560526786560 a560526786562 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786562) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u133642 a560526786562 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786568 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786568) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u2099722 a560526786568 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786592 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786592) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0321 RUPResearch.KernelBase.u2099722 a560526786592 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786688 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786688) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u133642 a560526786688 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526787072 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526787072) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_0312 RUPResearch.KernelBase.u133642 a560526787072 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526788608 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526788608) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_0312 RUPResearch.KernelBase.u2099722 a560526788608 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526794752 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526794752) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_0321 RUPResearch.KernelBase.u2099722 a560526794752 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526819328 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526819328) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_3012 RUPResearch.KernelBase.u133642 a560526819328 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526917632 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526917632) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0312 RUPResearch.KernelBase.u133642 a560526917632 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560527310848 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560527310848) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0312 RUPResearch.KernelBase.u2099722 a560527310848 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560528883712 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560528883712) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0321 RUPResearch.KernelBase.u2099722 a560528883712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560535175168 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535175168) ((3,2),true) ((4,1),true) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u133642 a560535175168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560526786560 a715550894120 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715550894120) ((3,2),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u689889647210 a715550894120 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a664212613160 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560526786560 a664212613160 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a715550894120 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715550894120) ((3,2),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u689889647210 a715550894120 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a172469780480 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469780992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469782528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469788672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469813248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172469911552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172470304768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172471877632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172478169088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a458110435970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a727636411010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r3 : RobS (insert first (PHP 5 4)) 1 (↑a172469780480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a172469780480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a172469780480 a172469780482 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780482) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u2099722 a172469780482 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a172469780480 a172469780482 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780482) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u2099722 a172469780482 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780488 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780488) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u133642 a172469780488 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780512 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780512) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_2103 RUPResearch.KernelBase.u133642 a172469780512 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780608 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780608) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1230 RUPResearch.KernelBase.u2099722 a172469780608 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469780992) ((2,3),true) ((3,3),true) (good_php_transport p5_34102 p4_1203 RUPResearch.KernelBase.u2099722 a172469780992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469782528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469782528) ((2,3),true) ((3,3),true) (good_php_transport p5_34102 p4_1203 RUPResearch.KernelBase.u133642 a172469782528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469788672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469788672) ((2,3),true) ((3,3),true) (good_php_transport p5_34102 p4_2103 RUPResearch.KernelBase.u133642 a172469788672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469813248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469813248) ((2,3),true) ((3,3),true) (good_php_transport p5_34102 p4_1230 RUPResearch.KernelBase.u2099722 a172469813248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469911552 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172469911552) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_1203 RUPResearch.KernelBase.u2099722 a172469911552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172470304768 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172470304768) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_1203 RUPResearch.KernelBase.u133642 a172470304768 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172471877632 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172471877632) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2103 RUPResearch.KernelBase.u133642 a172471877632 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172478169088 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172478169088) ((3,3),true) ((4,3),true) (good_php_transport p5_34201 p4_1230 RUPResearch.KernelBase.u2099722 a172478169088 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a727636411010 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727636411010) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u689889647210 a727636411010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780480 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172469780480 a172469780480 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172469780480 a458110435970 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458110435970) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u689889647210 a458110435970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a458110435970 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458110435970) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u689889647210 a458110435970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172469780480 a172469780480 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172469780480 a172469780480 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172469780480 a727636411010 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727636411010) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u689889647210 a727636411010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a146599313408 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599313410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599313416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599313440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599313536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599313920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599315456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599321600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599346176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599444480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146599837696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146601410560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146607702016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a458060499080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a714751903880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r4 : RobS (insert first (PHP 5 4)) 1 (↑a146599313408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146599313408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146599313408 a146599313410 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599313410) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u133642 a146599313410 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146599313408 a146599313410 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599313410) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u133642 a146599313410 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313416 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599313416) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u2099722 a146599313416 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313440 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599313440) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u133642 a146599313440 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313536 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599313536) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0231 RUPResearch.KernelBase.u2099722 a146599313536 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313920 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599313920) ((2,3),true) ((3,3),true) (good_php_transport p5_34102 p4_0213 RUPResearch.KernelBase.u133642 a146599313920 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599315456 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599315456) ((2,3),true) ((3,3),true) (good_php_transport p5_34102 p4_0213 RUPResearch.KernelBase.u2099722 a146599315456 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599321600 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599321600) ((2,3),true) ((3,3),true) (good_php_transport p5_34102 p4_2013 RUPResearch.KernelBase.u133642 a146599321600 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599346176 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599346176) ((2,3),true) ((3,3),true) (good_php_transport p5_34102 p4_0231 RUPResearch.KernelBase.u2099722 a146599346176 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599444480 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599444480) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_0213 RUPResearch.KernelBase.u133642 a146599444480 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599837696 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146599837696) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_0213 RUPResearch.KernelBase.u2099722 a146599837696 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146601410560 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601410560) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u133642 a146601410560 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146607702016 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146607702016) ((3,3),true) ((4,1),true) (good_php_transport p5_34201 p4_0231 RUPResearch.KernelBase.u2099722 a146607702016 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313408 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146599313408 a714751903880 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a714751903880) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u689889647210 a714751903880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313408 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146599313408 a458060499080 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458060499080) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u689889647210 a458060499080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313408 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146599313408 a458060499080 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458060499080) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u689889647210 a458060499080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313408 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146599313408 a714751903880 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a714751903880) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u689889647210 a714751903880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a43117445120 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117445632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117447168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117453312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117477888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117576192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43117969408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43119542272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43125833728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a457860751520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a663213875360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r5 : RobS (insert first (PHP 5 4)) 1 (↑a43117445120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a43117445120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a43117445120 a43117445122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445122) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u133642 a43117445122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a43117445120 a43117445122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445122) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u133642 a43117445122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445128 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445128) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_1023 RUPResearch.KernelBase.u133642 a43117445128 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445152 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445152) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u2099722 a43117445152 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445248) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0132 RUPResearch.KernelBase.u2099722 a43117445248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117445632) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_0123 RUPResearch.KernelBase.u133642 a43117445632 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117447168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117447168) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_1023 RUPResearch.KernelBase.u133642 a43117447168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117453312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117453312) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_0123 RUPResearch.KernelBase.u2099722 a43117453312 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117477888 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117477888) ((2,3),true) ((3,2),true) (good_php_transport p5_34102 p4_0132 RUPResearch.KernelBase.u2099722 a43117477888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117576192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117576192) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u133642 a43117576192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117969408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43117969408) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_1023 RUPResearch.KernelBase.u133642 a43117969408 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43119542272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43119542272) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u2099722 a43119542272 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43125833728 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43125833728) ((3,2),true) ((3,3),true) (good_php_transport p5_34201 p4_0132 RUPResearch.KernelBase.u2099722 a43125833728 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a663213875360 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663213875360) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u689889647210 a663213875360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a457860751520 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((3,2),true) ((3,2),true) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a43117445120 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43117445120 a457860751520 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((3,2),true) ((3,2),true) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a43117445120 a663213875360 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663213875360) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u689889647210 a663213875360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a687205253120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687205253122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687205253128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687205253152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687205253248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687205253632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687205255168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687205261312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687205285888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((4,2),false),((4,3),false)}

def a687238807552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((4,2),false),((4,3),false)}

def a687339470848 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((4,2),false),((4,3),false)}

def a687742124032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a689352736768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a713143421450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a726028126730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r6 : RobS (insert first (PHP 5 4)) 1 (↑a687205253120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a687205253120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687205253120 a687205253122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205253122) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u2099722 a687205253122 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687205253120 a687205253122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205253122) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u2099722 a687205253122 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205253128 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205253128) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2310 RUPResearch.KernelBase.u2099722 a687205253128 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205253152 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205253152) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u133642 a687205253152 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205253248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205253248) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_3201 RUPResearch.KernelBase.u133642 a687205253248 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205253632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205253632) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_2301 RUPResearch.KernelBase.u2099722 a687205253632 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205255168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205255168) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_2310 RUPResearch.KernelBase.u2099722 a687205255168 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205261312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205261312) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_2301 RUPResearch.KernelBase.u133642 a687205261312 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205285888 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687205285888) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_3201 RUPResearch.KernelBase.u133642 a687205285888 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a726028126730 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726028126730) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u689889647210 a726028126730 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a713143421450 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((4,1),true) ((4,1),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205253120 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687205253120 a687205253120 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687205253120 a687238807552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687238807552) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u2099722 a687238807552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687339470848 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687339470848) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_2310 RUPResearch.KernelBase.u2099722 a687339470848 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687742124032 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687742124032) ((3,3),true) ((4,1),true) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u133642 a687742124032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a689352736768 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689352736768) ((3,2),true) ((4,1),true) (good_php_transport p5_24301 p4_3201 RUPResearch.KernelBase.u133642 a689352736768 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a713143421450 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((4,1),true) ((4,1),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a726028126730 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726028126730) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u689889647210 a726028126730 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205253120 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687205253120 a687205253120 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a584124465152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124465154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124465160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124465184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124465280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124465664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124467200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124473344 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584124497920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

def a584158019584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((4,1),false),((4,3),false)}

def a584258682880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584661336064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((4,1),false),((4,3),false)}

def a586271948800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a662006473250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r7 : RobS (insert first (PHP 5 4)) 1 (↑a584124465152 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a584124465152 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584124465152 a584124465154 (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124465154) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_1302 RUPResearch.KernelBase.u2099722 a584124465154 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584124465152 a584124465154 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124465154) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_1302 RUPResearch.KernelBase.u2099722 a584124465154 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124465160 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124465160) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_1302 RUPResearch.KernelBase.u133642 a584124465160 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124465184 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124465184) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_1320 RUPResearch.KernelBase.u2099722 a584124465184 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124465280 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124465280) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_3102 RUPResearch.KernelBase.u133642 a584124465280 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124465664 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124465664) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_1302 RUPResearch.KernelBase.u2099722 a584124465664 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124467200 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124467200) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_1302 RUPResearch.KernelBase.u133642 a584124467200 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124473344 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124473344) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_1320 RUPResearch.KernelBase.u2099722 a584124473344 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124497920 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584124497920) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_3102 RUPResearch.KernelBase.u133642 a584124497920 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inr (branch_weaken a584124465152 a662006473250 ((2,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662006473250) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u689889647210 a662006473250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124465152 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584124465152 a662006473250 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662006473250) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u689889647210 a662006473250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124465152 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584124465152 a584158019584 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584158019584) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_1302 RUPResearch.KernelBase.u2099722 a584158019584 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584258682880 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584258682880) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_1302 RUPResearch.KernelBase.u133642 a584258682880 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584661336064 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584661336064) ((3,3),true) ((4,2),true) (good_php_transport p5_24301 p4_1320 RUPResearch.KernelBase.u2099722 a584661336064 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a586271948800 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271948800) ((3,2),true) ((4,2),true) (good_php_transport p5_24301 p4_3102 RUPResearch.KernelBase.u133642 a586271948800 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a662006473250 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662006473250) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u689889647210 a662006473250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124465152 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a584124465152 a662006473250 ((4,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662006473250) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_1302 RUPResearch.KernelBase.u689889647210 a662006473250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584124465152 a584124465152 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a558354268160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354268162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354268168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354268192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354268288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354268672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354270208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354276352 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558354300928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((4,0),false),((4,3),false)}

def a558387822592 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558488485888 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558891139072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((4,0),false),((4,3),false)}

def a560501751808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a662106941480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713645762600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r8 : RobS (insert first (PHP 5 4)) 1 (↑a558354268160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a558354268160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558354268160 a558354268162 (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354268162) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u133642 a558354268162 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558354268160 a558354268162 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354268162) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u133642 a558354268162 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268168 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354268168) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u2099722 a558354268168 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268192 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354268192) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_0321 RUPResearch.KernelBase.u2099722 a558354268192 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268288 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354268288) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u133642 a558354268288 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268672 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354268672) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_0312 RUPResearch.KernelBase.u133642 a558354268672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354270208 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354270208) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_0312 RUPResearch.KernelBase.u2099722 a558354270208 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354276352 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354276352) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_0321 RUPResearch.KernelBase.u2099722 a558354276352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354300928 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354300928) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_3012 RUPResearch.KernelBase.u133642 a558354300928 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268160 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354268160 a713645762600 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713645762600) ((4,1),true) ((4,1),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u689889647210 a713645762600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a662106941480 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662106941480) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u689889647210 a662106941480 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268160 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354268160 a558387822592 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558387822592) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_0312 RUPResearch.KernelBase.u133642 a558387822592 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558488485888 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558488485888) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_0312 RUPResearch.KernelBase.u2099722 a558488485888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558891139072 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558891139072) ((3,3),true) ((4,1),true) (good_php_transport p5_24301 p4_0321 RUPResearch.KernelBase.u2099722 a558891139072 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a560501751808 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501751808) ((3,2),true) ((4,1),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u133642 a560501751808 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268160 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354268160 a662106941480 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662106941480) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u689889647210 a662106941480 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a713645762600 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713645762600) ((4,1),true) ((4,1),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u689889647210 a713645762600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268160 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a171801313280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171801313282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171801313288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171801313312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171801313408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171801313792 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171801315328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171801321472 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171801346048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171834867712 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((4,1),false),((4,2),false)}

def a171935531008 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,1),false),((4,2),false)}

def a172338184192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a173948796928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a457458680450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a728037491330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r9 : RobS (insert first (PHP 5 4)) 1 (↑a171801313280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a171801313280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171801313280 a171801313282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801313282) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_1203 RUPResearch.KernelBase.u2099722 a171801313282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171801313280 a171801313282 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801313282) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_1203 RUPResearch.KernelBase.u2099722 a171801313282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801313288 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801313288) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_1203 RUPResearch.KernelBase.u133642 a171801313288 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801313312 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801313312) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_2103 RUPResearch.KernelBase.u133642 a171801313312 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801313408 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801313408) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_1230 RUPResearch.KernelBase.u2099722 a171801313408 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801313792 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801313792) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_1203 RUPResearch.KernelBase.u2099722 a171801313792 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801315328 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801315328) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_1203 RUPResearch.KernelBase.u133642 a171801315328 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801321472 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801321472) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_2103 RUPResearch.KernelBase.u133642 a171801321472 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801346048 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171801346048) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_1230 RUPResearch.KernelBase.u2099722 a171801346048 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a728037491330 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728037491330) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_1203 RUPResearch.KernelBase.u689889647210 a728037491330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801313280 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171801313280 a171801313280 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171801313280 a457458680450 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457458680450) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_1203 RUPResearch.KernelBase.u689889647210 a457458680450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171834867712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171834867712) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_1203 RUPResearch.KernelBase.u2099722 a171834867712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171935531008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171935531008) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_1203 RUPResearch.KernelBase.u133642 a171935531008 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a172338184192 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172338184192) ((2,3),true) ((3,3),true) (good_php_transport p5_24301 p4_2103 RUPResearch.KernelBase.u133642 a172338184192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a173948796928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173948796928) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_1230 RUPResearch.KernelBase.u2099722 a173948796928 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a457458680450 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457458680450) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_1203 RUPResearch.KernelBase.u689889647210 a457458680450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171801313280 a171801313280 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171801313280 a171801313280 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171801313280 a728037491330 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728037491330) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_1203 RUPResearch.KernelBase.u689889647210 a728037491330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a146031116288 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031116290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031116296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031116320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031116416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031116800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031118336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031124480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031149056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146064670720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146165334016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,0),false),((4,2),false)}

def a146567987200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a148178599936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a457559148680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a715253254280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r10 : RobS (insert first (PHP 5 4)) 1 (↑a146031116288 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146031116288 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146031116288 a146031116290 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031116290) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u133642 a146031116290 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146031116288 a146031116290 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031116290) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u133642 a146031116290 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116296 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031116296) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u2099722 a146031116296 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116320 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031116320) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u133642 a146031116320 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116416 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031116416) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0231 RUPResearch.KernelBase.u2099722 a146031116416 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116800 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031116800) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_0213 RUPResearch.KernelBase.u133642 a146031116800 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031118336 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031118336) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_0213 RUPResearch.KernelBase.u2099722 a146031118336 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031124480 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031124480) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_2013 RUPResearch.KernelBase.u133642 a146031124480 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031149056 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146031149056) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_0231 RUPResearch.KernelBase.u2099722 a146031149056 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116288 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146031116288 a715253254280 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715253254280) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u689889647210 a715253254280 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116288 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146031116288 a457559148680 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457559148680) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u689889647210 a457559148680 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146064670720 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146064670720) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0213 RUPResearch.KernelBase.u133642 a146064670720 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146165334016 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146165334016) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0213 RUPResearch.KernelBase.u2099722 a146165334016 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146567987200 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567987200) ((2,3),true) ((3,3),true) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u133642 a146567987200 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a148178599936 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148178599936) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0231 RUPResearch.KernelBase.u2099722 a148178599936 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116288 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146031116288 a457559148680 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457559148680) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u689889647210 a457559148680 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116288 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146031116288 a715253254280 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715253254280) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u689889647210 a715253254280 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a42950328320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950328322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950328328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950328352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950328448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950328832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950330368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950336512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950361088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42983882752 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a43084546048 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43487199232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45097811968 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,0),false),((4,1),false)}

def a457961021600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a664116306080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r11 : RobS (insert first (PHP 5 4)) 1 (↑a42950328320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a42950328320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42950328320 a42950328322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950328322) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u133642 a42950328322 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42950328320 a42950328322 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950328322) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u133642 a42950328322 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950328328 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950328328) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_1023 RUPResearch.KernelBase.u133642 a42950328328 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950328352 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950328352) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u2099722 a42950328352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950328448 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950328448) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0132 RUPResearch.KernelBase.u2099722 a42950328448 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950328832 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950328832) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_0123 RUPResearch.KernelBase.u133642 a42950328832 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950330368 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950330368) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_1023 RUPResearch.KernelBase.u133642 a42950330368 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950336512 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950336512) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_0123 RUPResearch.KernelBase.u2099722 a42950336512 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950361088 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950361088) ((2,3),true) ((3,2),true) (good_php_transport p5_24103 p4_0132 RUPResearch.KernelBase.u2099722 a42950361088 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950328320 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42950328320 a42950328320 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42950328320 a664116306080 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664116306080) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u689889647210 a664116306080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a457961021600 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961021600) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_0123 RUPResearch.KernelBase.u689889647210 a457961021600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42983882752 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983882752) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0123 RUPResearch.KernelBase.u133642 a42983882752 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a43084546048 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43084546048) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_1023 RUPResearch.KernelBase.u133642 a43084546048 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a43487199232 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43487199232) ((2,3),true) ((3,3),true) (good_php_transport p5_24301 p4_0123 RUPResearch.KernelBase.u2099722 a43487199232 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a45097811968 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097811968) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0132 RUPResearch.KernelBase.u2099722 a45097811968 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a42950328320 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42950328320 a42950328320 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42950328320 a457961021600 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961021600) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_0123 RUPResearch.KernelBase.u689889647210 a457961021600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42950328320 a664116306080 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664116306080) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u689889647210 a664116306080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a2694840320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2694840322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2694840328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2694840352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2694840448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2694840832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2694842368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2694848512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a2694873088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false)}

def a11284774912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false)}

def a37054578688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a45745768970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45795904010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a140133793792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a552450654208 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

theorem r12 : RobS (insert first (PHP 5 4)) 1 (↑a2694840320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2694840320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2694840320 a2694840322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694840322) ((4,1),true) ((4,2),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u2099722 a2694840322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2694840320 a2694840322 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694840322) ((4,1),true) ((4,2),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u2099722 a2694840322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694840328 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694840328) ((4,1),true) ((4,2),true) (good_php_transport p5_23014 p4_2310 RUPResearch.KernelBase.u2099722 a2694840328 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694840352 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694840352) ((4,1),true) ((4,2),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u133642 a2694840352 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694840448 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694840448) ((4,1),true) ((4,2),true) (good_php_transport p5_23014 p4_3201 RUPResearch.KernelBase.u133642 a2694840448 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694840832 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694840832) ((4,1),true) ((4,2),true) (good_php_transport p5_23104 p4_2301 RUPResearch.KernelBase.u2099722 a2694840832 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694842368 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694842368) ((4,1),true) ((4,2),true) (good_php_transport p5_23104 p4_2310 RUPResearch.KernelBase.u2099722 a2694842368 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694848512 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694848512) ((4,1),true) ((4,2),true) (good_php_transport p5_23104 p4_2301 RUPResearch.KernelBase.u133642 a2694848512 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694873088 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2694873088) ((4,1),true) ((4,2),true) (good_php_transport p5_23104 p4_3201 RUPResearch.KernelBase.u133642 a2694873088 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a45795904010 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,2),true) ((4,3),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a45745768970 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,2),true) ((4,3),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694840320 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2694840320 a2694840320 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2694840320 a45745768970 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,2),true) ((4,3),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a45795904010 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,2),true) ((4,3),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a2694840320 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2694840320 a2694840320 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2694840320 a11284774912 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11284774912) ((4,1),true) ((4,2),true) (good_php_transport p5_23401 p4_2301 RUPResearch.KernelBase.u2099722 a11284774912 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a37054578688 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054578688) ((4,2),true) ((4,3),true) (good_php_transport p5_23401 p4_2310 RUPResearch.KernelBase.u2099722 a37054578688 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a140133793792 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133793792) ((4,1),true) ((4,3),true) (good_php_transport p5_23401 p4_2301 RUPResearch.KernelBase.u133642 a140133793792 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2694840320 a552450654208 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552450654208) ((4,1),true) ((4,2),true) (good_php_transport p5_23401 p4_3201 RUPResearch.KernelBase.u133642 a552450654208 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2290614272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290614274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290614280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290614304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290614400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290614784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290616320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290622464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a2290647040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false)}

def a10880548864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a36650352640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139729567744 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a148623663650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148874338850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a552046428160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

theorem r13 : RobS (insert first (PHP 5 4)) 1 (↑a2290614272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2290614272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2290614272 a2290614274 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614274) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u2099722 a2290614274 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2290614272 a2290614274 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614274) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u2099722 a2290614274 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614280 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614280) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u133642 a2290614280 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614304 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614304) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_1320 RUPResearch.KernelBase.u2099722 a2290614304 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614400 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614400) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_3102 RUPResearch.KernelBase.u133642 a2290614400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614784 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614784) ((3,2),true) ((4,1),true) (good_php_transport p5_23104 p4_1302 RUPResearch.KernelBase.u2099722 a2290614784 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290616320 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290616320) ((3,2),true) ((4,1),true) (good_php_transport p5_23104 p4_1302 RUPResearch.KernelBase.u133642 a2290616320 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290622464 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290622464) ((3,2),true) ((4,1),true) (good_php_transport p5_23104 p4_1320 RUPResearch.KernelBase.u2099722 a2290622464 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290647040 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290647040) ((3,2),true) ((4,1),true) (good_php_transport p5_23104 p4_3102 RUPResearch.KernelBase.u133642 a2290647040 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a148874338850 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((4,1),true) ((4,3),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a148623663650 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a148623663650 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a148874338850 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((4,1),true) ((4,3),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a10880548864 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10880548864) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u2099722 a10880548864 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a36650352640 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36650352640) ((3,2),true) ((4,2),true) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u133642 a36650352640 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a139729567744 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139729567744) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_1320 RUPResearch.KernelBase.u2099722 a139729567744 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a552046428160 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046428160) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_3102 RUPResearch.KernelBase.u133642 a552046428160 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2189557760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189557762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189557768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189557792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189557888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189558272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189559808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189565952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a2189590528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false)}

def a10779492352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a36549296128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a139628511232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,2),false)}

def a174393272360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a551945371648 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

theorem r14 : RobS (insert first (PHP 5 4)) 1 (↑a2189557760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2189557760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2189557760 a2189557762 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557762) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u133642 a2189557762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2189557760 a2189557762 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557762) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u133642 a2189557762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557768 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557768) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u2099722 a2189557768 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557792 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557792) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_0321 RUPResearch.KernelBase.u2099722 a2189557792 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557888 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557888) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u133642 a2189557888 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189558272 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189558272) ((3,2),true) ((4,1),true) (good_php_transport p5_23104 p4_0312 RUPResearch.KernelBase.u133642 a2189558272 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189559808 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189559808) ((3,2),true) ((4,1),true) (good_php_transport p5_23104 p4_0312 RUPResearch.KernelBase.u2099722 a2189559808 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189565952 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189565952) ((3,2),true) ((4,1),true) (good_php_transport p5_23104 p4_0321 RUPResearch.KernelBase.u2099722 a2189565952 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189590528 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189590528) ((3,2),true) ((4,1),true) (good_php_transport p5_23104 p4_3012 RUPResearch.KernelBase.u133642 a2189590528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a2189557760 a174393272360 ((2,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a174393272360 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a174393272360 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a2189557760 a174393272360 ((3,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a10779492352 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10779492352) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u133642 a10779492352 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a36549296128 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36549296128) ((3,2),true) ((4,2),true) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u2099722 a36549296128 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a139628511232 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139628511232) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_0321 RUPResearch.KernelBase.u2099722 a139628511232 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a551945371648 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945371648) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_3012 RUPResearch.KernelBase.u133642 a551945371648 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a673710080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673710082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673710088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673710112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673710208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673710592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673712128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673718272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673742848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a9263644672 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false)}

def a35033448448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a138112663552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a550429523968 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,3),false)}

def a560135242370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a561188078210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r15 : RobS (insert first (PHP 5 4)) 1 (↑a673710080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a673710080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a673710080 a673710082 (by decide +kernel) (good_php_insert_witness (C := first) (U := a673710082) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u2099722 a673710082 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a673710080 a673710082 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673710082) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u2099722 a673710082 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673710088 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673710088) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u133642 a673710088 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673710112 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673710112) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2103 RUPResearch.KernelBase.u133642 a673710112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673710208 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673710208) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_1230 RUPResearch.KernelBase.u2099722 a673710208 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673710592 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673710592) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_1203 RUPResearch.KernelBase.u2099722 a673710592 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673712128 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673712128) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_1203 RUPResearch.KernelBase.u133642 a673712128 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673718272 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673718272) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_2103 RUPResearch.KernelBase.u133642 a673718272 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673742848 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673742848) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_1230 RUPResearch.KernelBase.u2099722 a673742848 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a561188078210 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561188078210) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u689889647210 a561188078210 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673710080 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673710080 a673710080 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673710080 a560135242370 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560135242370) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u689889647210 a560135242370 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a560135242370 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560135242370) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u689889647210 a560135242370 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673710080 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673710080 a673710080 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673710080 a561188078210 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561188078210) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u689889647210 a561188078210 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a9263644672 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9263644672) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_1203 RUPResearch.KernelBase.u2099722 a9263644672 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a35033448448 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35033448448) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_1203 RUPResearch.KernelBase.u133642 a35033448448 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a138112663552 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112663552) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2103 RUPResearch.KernelBase.u133642 a138112663552 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a550429523968 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550429523968) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u2099722 a550429523968 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

#print axioms r15

end RUPResearch.KernelDominance6
