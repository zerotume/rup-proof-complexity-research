import KernelDominance7Node7

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137978060954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978061466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978063002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978093722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a172337799322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r128 : RobS (insert first (PHP 5 4)) 1 (↑a137978060954 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137978060954 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137978060954 a137978061466 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978061466) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551911850602 a137978061466 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137978060954 a137978060954 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a137978061466 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978061466) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551911850602 a137978061466 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a137978063002 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978063002) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_0132 RUPResearch.KernelBase.u551912243818 a137978063002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a137978093722 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978093722) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u551912243818 a137978093722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a689886109850 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a172480669850 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a138011615386 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011615386) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u551911850602 a138011615386 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a138112278682 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112278682) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u551912243818 a138112278682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a140125544602 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125544602) ((2,3),true) ((4,1),false) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u551912243818 a140125544602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a146567995546 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567995546) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u551911850602 a146567995546 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a172337799322 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337799322) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u551912243818 a172337799322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a687733874842 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733874842) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u551912243818 a687733874842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8634565130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634567178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634573322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634597898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a42994303498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r129 : RobS (insert first (PHP 5 4)) 1 (↑a8634565130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8634565130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8634565130 a560537895530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8634565130 a8634565130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a8634565130 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a560537895530 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a146610397850 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a8634565130 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a8634567178 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634567178) ((3,2),true) ((3,3),true) (good_php_transport p5_20134 p4_1230 RUPResearch.KernelBase.u551911850602 a8634567178 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a8634573322 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634573322) ((3,2),true) ((3,3),true) (good_php_transport p5_20134 p4_1230 RUPResearch.KernelBase.u551912243818 a8634573322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a8634597898 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634597898) ((3,2),true) ((3,3),true) (good_php_transport p5_20134 p4_1320 RUPResearch.KernelBase.u551912243818 a8634597898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a8634565130 a8634565130 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a8634565130 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a8634565130 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a8634565130 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a8634565130 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a8768782858 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782858) ((3,2),true) ((3,3),true) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551911850602 a8768782858 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a9171436042 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436042) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551912243818 a9171436042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a10782048778 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048778) ((3,2),true) ((4,1),false) (good_php_transport p5_20314 p4_1320 RUPResearch.KernelBase.u551912243818 a10782048778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a8634565130 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565130 a42994303498 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994303498) ((4,1),false) ((4,1),false) (good_php_transport p5_20413 p4_1230 RUPResearch.KernelBase.u551911850602 a42994303498 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a146073518602 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073518602) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1230 RUPResearch.KernelBase.u551912243818 a146073518602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565130 a558390379018 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390379018) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_1320 RUPResearch.KernelBase.u551912243818 a558390379018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8624145065 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624147113 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624153257 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624177833 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a42983883433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r130 : RobS (insert first (PHP 5 4)) 1 (↑a8624145065 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8624145065 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8624145065 a8624147113 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8624145065 a8624145065 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624147113 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624147113) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551911850602 a8624147113 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624153257 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624153257) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1230 RUPResearch.KernelBase.u551912243818 a8624153257 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624177833 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624177833) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1320 RUPResearch.KernelBase.u551912243818 a8624177833 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a560533766825 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a146609414825 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a8758362793 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362793) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u551911850602 a8758362793 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a9161015977 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9161015977) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u551912243818 a9161015977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a10771628713 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771628713) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1320 RUPResearch.KernelBase.u551912243818 a10771628713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a8624145065 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8624145065 a42983883433 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983883433) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u551911850602 a42983883433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a146063098537 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146063098537) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u551912243818 a146063098537 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8624145065 a558379958953 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379958953) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1320 RUPResearch.KernelBase.u551912243818 a558379958953 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8634565250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634567298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634573442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634598018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a42994303618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r131 : RobS (insert first (PHP 5 4)) 1 (↑a8634565250 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8634565250 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8634565250 a146610397850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8634565250 a8634565250 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a146610397850 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a43128523430 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128523430) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128523430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a8634565250 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a8634565250 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a8634567298 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634567298) ((3,2),true) ((3,3),true) (good_php_transport p5_21034 p4_1320 RUPResearch.KernelBase.u551912243818 a8634567298 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a8634573442 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634573442) ((3,2),true) ((3,3),true) (good_php_transport p5_21034 p4_2310 RUPResearch.KernelBase.u551912243818 a8634573442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a8634598018 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634598018) ((3,2),true) ((3,3),true) (good_php_transport p5_20134 p4_3120 RUPResearch.KernelBase.u551911850602 a8634598018 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a8634565250 a8634565250 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a8634565250 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a8634565250 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a8634565250 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a8634565250 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a8768782978 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782978) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_1320 RUPResearch.KernelBase.u551912243818 a8768782978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a9171436162 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436162) ((3,3),true) ((4,1),false) (good_php_transport p5_23014 p4_2310 RUPResearch.KernelBase.u551912243818 a9171436162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a10782048898 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048898) ((3,2),true) ((4,1),false) (good_php_transport p5_20314 p4_3120 RUPResearch.KernelBase.u551911850602 a10782048898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a8634565250 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565250 a42994303618 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994303618) ((4,1),false) ((4,1),false) (good_php_transport p5_24013 p4_1320 RUPResearch.KernelBase.u551912243818 a42994303618 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a146073518722 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073518722) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2310 RUPResearch.KernelBase.u551912243818 a146073518722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565250 a558390379138 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390379138) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_3120 RUPResearch.KernelBase.u551911850602 a558390379138 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a8634565154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634567202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634573346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634597922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a42994303522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r132 : RobS (insert first (PHP 5 4)) 1 (↑a8634565154 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8634565154 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8634565154 a560537895530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8634565154 a8634565154 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a560537895530 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a8634565154 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a43128523430 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128523430) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128523430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a8634565154 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a8634567202 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634567202) ((3,2),true) ((3,3),true) (good_php_transport p5_21034 p4_1230 RUPResearch.KernelBase.u551912243818 a8634567202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a8634573346 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634573346) ((3,2),true) ((3,3),true) (good_php_transport p5_20134 p4_2130 RUPResearch.KernelBase.u551911850602 a8634573346 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a8634597922 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8634597922) ((3,2),true) ((3,3),true) (good_php_transport p5_20134 p4_2310 RUPResearch.KernelBase.u551912243818 a8634597922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a8634565154 a8634565154 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a8634565154 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a8634565154 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a8634565154 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a8634565154 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a8768782882 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782882) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_1230 RUPResearch.KernelBase.u551912243818 a8768782882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a9171436066 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9171436066) ((3,3),true) ((4,1),false) (good_php_transport p5_20314 p4_2130 RUPResearch.KernelBase.u551911850602 a9171436066 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a10782048802 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048802) ((3,2),true) ((4,1),false) (good_php_transport p5_20314 p4_2310 RUPResearch.KernelBase.u551912243818 a10782048802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a8634565154 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565154 a42994303522 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42994303522) ((4,1),false) ((4,1),false) (good_php_transport p5_24013 p4_1230 RUPResearch.KernelBase.u551912243818 a42994303522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a146073518626 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146073518626) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_2130 RUPResearch.KernelBase.u551911850602 a146073518626 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8634565154 a558390379042 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558390379042) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_2310 RUPResearch.KernelBase.u551912243818 a558390379042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8632009385 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a8632011433 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a8632017577 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a8632042153 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a42991747753 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r133 : RobS (insert first (PHP 5 4)) 1 (↑a8632009385 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8632009385 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8632009385 a8632011433 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632011433) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u551912243818 a8632011433 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8632009385 a8632009385 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a8632009385 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a8632009385 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a8632009385 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a8632009385 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a8632011433 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632011433) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_1320 RUPResearch.KernelBase.u551912243818 a8632011433 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a8632017577 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632017577) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_2310 RUPResearch.KernelBase.u551912243818 a8632017577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a8632042153 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632042153) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3120 RUPResearch.KernelBase.u551911850602 a8632042153 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a8632009385 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a146609414825 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a43128326825 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128326825) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128326825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a8632009385 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a8632009385 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a8766227113 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8766227113) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_1320 RUPResearch.KernelBase.u551912243818 a8766227113 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a9168880297 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9168880297) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_2310 RUPResearch.KernelBase.u551912243818 a9168880297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a10779493033 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10779493033) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_3120 RUPResearch.KernelBase.u551911850602 a10779493033 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a8632009385 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8632009385 a42991747753 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42991747753) ((4,1),false) ((4,1),false) (good_php_transport p5_04213 p4_1320 RUPResearch.KernelBase.u551912243818 a42991747753 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a146070962857 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146070962857) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_2310 RUPResearch.KernelBase.u551912243818 a146070962857 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8632009385 a558387823273 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558387823273) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3120 RUPResearch.KernelBase.u551911850602 a558387823273 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a8625717929 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8625719977 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8625726121 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8625750697 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a42985456297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r134 : RobS (insert first (PHP 5 4)) 1 (↑a8625717929 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8625717929 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8625717929 a8625719977 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625719977) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551912243818 a8625719977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8625717929 a8625717929 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a8625717929 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a8625717929 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a8625717929 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a8625717929 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a8625719977 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625719977) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_1230 RUPResearch.KernelBase.u551912243818 a8625719977 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a8625726121 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625726121) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2130 RUPResearch.KernelBase.u551911850602 a8625726121 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a8625750697 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625750697) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_2310 RUPResearch.KernelBase.u551912243818 a8625750697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a8625717929 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a560533766825 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a8625717929 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a43128326825 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128326825) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128326825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a8625717929 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a8759935657 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8759935657) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1230 RUPResearch.KernelBase.u551912243818 a8759935657 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a9162588841 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9162588841) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_2130 RUPResearch.KernelBase.u551911850602 a9162588841 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a10773201577 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10773201577) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_2310 RUPResearch.KernelBase.u551912243818 a10773201577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a8625717929 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8625717929 a42985456297 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42985456297) ((4,1),false) ((4,1),false) (good_php_transport p5_04213 p4_1230 RUPResearch.KernelBase.u551912243818 a42985456297 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a146064671401 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146064671401) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2130 RUPResearch.KernelBase.u551911850602 a146064671401 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8625717929 a558381531817 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558381531817) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2310 RUPResearch.KernelBase.u551912243818 a558381531817 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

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

def a558347847682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false),((4,3),false)}

def a584117651458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false),((4,3),false)}

def a687196866562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false),((4,3),false)}

theorem r135 : RobS (insert first (PHP 5 4)) 1 (↑a549757913090 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549757913090 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757913090 a549757913098 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913098) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u2149581322 a549757913098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549757913098 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913098) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u2149581322 a549757913098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913122 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913122) ((2,3),true) ((3,2),true) (good_php_transport p5_02143 p4_2013 RUPResearch.KernelBase.u2149581322 a549757913122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913218 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913218) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_3012 RUPResearch.KernelBase.u2149581322 a549757913218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913602 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913602) ((2,3),true) ((3,2),true) (good_php_transport p5_10243 p4_0123 RUPResearch.KernelBase.u2149581322 a549757913602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549757921282 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757921282) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_2103 RUPResearch.KernelBase.u2149581322 a549757921282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757945858 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757945858) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_3102 RUPResearch.KernelBase.u2149581322 a549757945858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549758044162 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758044162) ((2,3),true) ((3,2),true) (good_php_transport p5_20143 p4_0213 RUPResearch.KernelBase.u2149581322 a549758044162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549758437378 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758437378) ((2,3),true) ((3,2),true) (good_php_transport p5_21043 p4_1203 RUPResearch.KernelBase.u2149581322 a549758437378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549766301698 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549766301698) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_3201 RUPResearch.KernelBase.u2149581322 a549766301698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549791467522 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791467522) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u550293209602 a549791467522 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549892130818 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892130818) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_1023 RUPResearch.KernelBase.u550293209602 a549892130818 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a550294784002 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294784002) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u550293209602 a550294784002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a551905396738 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551905396738) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a558347847682 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347847682) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u2149581322 a558347847682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a584117651458 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584117651458) ((4,1),false) ((4,1),false) (good_php_transport p5_41023 p4_1302 RUPResearch.KernelBase.u2149581322 a584117651458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a687196866562 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687196866562) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u2149581322 a687196866562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137447344130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447352322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false),((4,2),false)}

def a137447376898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false),((4,2),false)}

def a137447475202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false),((4,2),false)}

def a137447868418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false),((4,2),false)}

def a137449441282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((4,2),false)}

def a137480898562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a146037278722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false),((4,2),false)}

def a171807082498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false),((4,2),false)}

def a687203158018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false),((4,3),false)}

theorem r136 : RobS (insert first (PHP 5 4)) 1 (↑a137447344130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137447344130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447344130 a137447344138 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344138) ((3,2),true) ((3,3),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u2149581322 a137447344138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137447344138 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344138) ((3,2),true) ((3,3),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u2149581322 a137447344138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344162 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344162) ((3,2),true) ((3,3),true) (good_php_transport p5_04123 p4_2013 RUPResearch.KernelBase.u2149581322 a137447344162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344258 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344258) ((3,2),true) ((3,3),true) (good_php_transport p5_02143 p4_3012 RUPResearch.KernelBase.u2149581322 a137447344258 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344642 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344642) ((3,2),true) ((3,3),true) (good_php_transport p5_10423 p4_0123 RUPResearch.KernelBase.u2149581322 a137447344642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137447352322 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447352322) ((3,2),true) ((3,3),true) (good_php_transport p5_14023 p4_2103 RUPResearch.KernelBase.u2149581322 a137447352322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447376898 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447376898) ((3,2),true) ((3,3),true) (good_php_transport p5_12043 p4_3102 RUPResearch.KernelBase.u2149581322 a137447376898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447475202 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447475202) ((3,2),true) ((3,3),true) (good_php_transport p5_20143 p4_0312 RUPResearch.KernelBase.u2149581322 a137447475202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447868418 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447868418) ((3,2),true) ((3,3),true) (good_php_transport p5_21043 p4_1302 RUPResearch.KernelBase.u2149581322 a137447868418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137449441282 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137449441282) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u2149581322 a137449441282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137480898562 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480898562) ((3,2),true) ((3,3),true) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u550293209602 a137480898562 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137581561858 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581561858) ((3,2),true) ((3,3),true) (good_php_transport p5_13042 p4_1023 RUPResearch.KernelBase.u550293209602 a137581561858 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137984215042 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137984215042) ((3,3),true) ((4,1),false) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u550293209602 a137984215042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a139594827778 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594827778) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u550293209602 a139594827778 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a146037278722 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146037278722) ((3,2),true) ((3,3),true) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u2149581322 a146037278722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a171807082498 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171807082498) ((4,1),false) ((4,1),false) (good_php_transport p5_41023 p4_1203 RUPResearch.KernelBase.u2149581322 a171807082498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a687203158018 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687203158018) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_3201 RUPResearch.KernelBase.u2149581322 a687203158018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a551911727210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a586271465578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r137 : RobS (insert first (PHP 5 4)) 1 (↑a551911727210 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911727210 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911727210 a586406209130 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911727210 a551911727210 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911727210 a551911727210 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911727210 a551911727210 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911727210 a551911727210 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911727210 a586406209130 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a560535349610 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a551911727210 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911727210 a551911727210 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911727210 a551911858282 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911858282) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u551912243818 a551911858282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a551912251498 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912251498) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u551912243818 a551912251498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a551913824362 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913824362) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_2013 RUPResearch.KernelBase.u551911850602 a551913824362 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a551911727210 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911727210 a551945281642 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945281642) ((3,2),true) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u551912243818 a551945281642 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a552045944938 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045944938) ((3,2),true) ((4,1),false) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u551912243818 a552045944938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a586808336490 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808336490) ((4,1),false) ((4,1),false) (good_php_transport p5_12304 p4_0132 u174392877216 a586808336490 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a551911727210 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911727210 a560501661802 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501661802) ((3,2),true) ((4,1),false) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u551912243818 a560501661802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a586271465578 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271465578) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_1203 RUPResearch.KernelBase.u551912243818 a586271465578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a689350680682 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350680682) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_2013 RUPResearch.KernelBase.u551911850602 a689350680682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911727210 a551911727210 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551911721066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a560535341418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),true),((1,1),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a586271459434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r138 : RobS (insert first (PHP 5 4)) 1 (↑a551911721066 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911721066 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911721066 a560535341418 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535341418) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_0213 u561055433322 a560535341418 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911721066 a551911721066 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911721066 a560535341418 ((1,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535341418) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_0213 u561055433322 a560535341418 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a560535349610 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535349610) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u689889647210 a560535349610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551911852138 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911852138) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u551912243818 a551911852138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551912245354 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912245354) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u551911850602 a551912245354 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551913818218 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913818218) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_1203 RUPResearch.KernelBase.u551912243818 a551913818218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a551945275498 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((3,2),true) ((4,1),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a552045938794 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045938794) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u551911850602 a552045938794 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a586808330346 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808330346) ((4,1),false) ((4,1),false) (good_php_transport p5_12403 p4_0231 u174392877216 a586808330346 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911721066 a560501655658 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501655658) ((3,2),true) ((4,1),false) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u551912243818 a560501655658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a586271459434 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271459434) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u551911850602 a586271459434 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a689350674538 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350674538) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_1203 RUPResearch.KernelBase.u551912243818 a689350674538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911721066 a551911721066 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551911719530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a586271457898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a586406200938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,1),true),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r139 : RobS (insert first (PHP 5 4)) 1 (↑a551911719530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911719530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911719530 a586406200938 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406200938) ((4,1),false) ((4,1),false) (good_php_transport p5_02314 p4_1203 u561055433322 a586406200938 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719530 a551911719530 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719530 a586406200938 ((1,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406200938) ((4,1),false) ((4,1),false) (good_php_transport p5_02314 p4_1203 u561055433322 a586406200938 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586406209130 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406209130) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u689889647210 a586406209130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551911850602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911850602) ((3,2),true) ((4,1),false) RUPResearch.KernelBase.good551911850602 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551912243818 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912243818) ((3,2),true) ((4,1),false) RUPResearch.KernelBase.good551912243818 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551913816682 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551913816682) ((3,2),true) ((4,1),false) (good_php_transport p5_01234 p4_0213 RUPResearch.KernelBase.u551912243818 a551913816682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a551945273962 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a552045937258 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),true) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586808328810 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586808328810) ((4,1),false) ((4,1),false) (good_php_transport p5_12304 p4_0132 u174392877090 a586808328810 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719530 a560501654122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501654122) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551911850602 a560501654122 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a586271457898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271457898) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u551912243818 a586271457898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a689350673002 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350673002) ((3,2),true) ((4,1),false) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u551912243818 a689350673002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911719530 a551911719530 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137977962650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a172337701018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r140 : RobS (insert first (PHP 5 4)) 1 (↑a137977962650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137977962650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977962650 a172472444570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977962650 a137977962650 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a172472444570 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a146601585050 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137978093722 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978093722) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u551912243818 a137978093722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137978486938 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978486938) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u551912243818 a137978486938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a137986351258 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986351258) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u551911850602 a137986351258 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a138011517082 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011517082) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u551912243818 a138011517082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a138112180378 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112180378) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u551912243818 a138112180378 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a140125446298 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125446298) ((2,3),true) ((4,1),false) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u551911850602 a140125446298 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a146567897242 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567897242) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u551912243818 a146567897242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a172337701018 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337701018) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u551912243818 a172337701018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977962650 a137977962650 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977962650 a687733776538 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733776538) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u551911850602 a687733776538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a137977931930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a146601552282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a172337670298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r141 : RobS (insert first (PHP 5 4)) 1 (↑a137977931930 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137977931930 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977931930 a146601552282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601552282) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0312 u561055433322 a146601552282 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977931930 a137977931930 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977931930 a146601552282 ((1,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601552282) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0312 u561055433322 a146601552282 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a146601585050 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601585050) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601585050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137978063002 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978063002) ((2,3),true) ((3,3),true) (good_php_transport p5_02134 p4_0132 RUPResearch.KernelBase.u551912243818 a137978063002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137978456218 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978456218) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1032 RUPResearch.KernelBase.u551911850602 a137978456218 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a137986320538 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986320538) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_1302 RUPResearch.KernelBase.u551912243818 a137986320538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a138011486362 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011486362) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0132 RUPResearch.KernelBase.u551912243818 a138011486362 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a138112149658 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112149658) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_1032 RUPResearch.KernelBase.u551911850602 a138112149658 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a140125415578 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125415578) ((2,3),true) ((4,1),false) (good_php_transport p5_01324 p4_1302 RUPResearch.KernelBase.u551912243818 a140125415578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a146567866522 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567866522) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u551912243818 a146567866522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a172337670298 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337670298) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_1032 RUPResearch.KernelBase.u551911850602 a172337670298 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977931930 a137977931930 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977931930 a687733745818 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733745818) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_1302 RUPResearch.KernelBase.u551912243818 a687733745818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a137977930394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a172337668762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a172472411802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r142 : RobS (insert first (PHP 5 4)) 1 (↑a137977930394 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137977930394 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977930394 a172472411802 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472411802) ((4,1),false) ((4,1),false) (good_php_transport p5_02314 p4_1302 u561055433322 a172472411802 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977930394 a137977930394 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977930394 a172472411802 ((1,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472411802) ((4,1),false) ((4,1),false) (good_php_transport p5_02314 p4_1302 u561055433322 a172472411802 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a172472444570 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172472444570) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u689889647210 a172472444570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137978061466 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978061466) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551911850602 a137978061466 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137978454682 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137978454682) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_0132 RUPResearch.KernelBase.u551912243818 a137978454682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a137986319002 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137986319002) ((3,3),true) ((4,1),false) (good_php_transport p5_01234 p4_0312 RUPResearch.KernelBase.u551912243818 a137986319002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a138011484826 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011484826) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551911850602 a138011484826 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a138112148122 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112148122) ((2,3),true) ((3,3),true) (good_php_transport p5_01324 p4_0132 RUPResearch.KernelBase.u551912243818 a138112148122 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a140125414042 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125414042) ((2,3),true) ((4,1),false) (good_php_transport p5_01324 p4_0312 RUPResearch.KernelBase.u551912243818 a140125414042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a146567864986 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567864986) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551911850602 a146567864986 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a172337668762 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337668762) ((4,1),false) ((4,1),false) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u551912243818 a172337668762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137977930394 a137977930394 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977930394 a687733744282 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733744282) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u551912243818 a687733744282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8623653545 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a42983391913 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r143 : RobS (insert first (PHP 5 4)) 1 (↑a8623653545 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8623653545 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623653545 a146601581225 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623653545 a8623653545 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a146601581225 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146601581225) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u689889647210 a146601581225 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a43118143145 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43118143145) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u689889647210 a43118143145 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8624177833 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624177833) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1320 RUPResearch.KernelBase.u551912243818 a8624177833 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8625750697 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625750697) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_2310 RUPResearch.KernelBase.u551912243818 a8625750697 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8632042153 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8632042153) ((3,2),true) ((3,3),true) (good_php_transport p5_01234 p4_3120 RUPResearch.KernelBase.u551911850602 a8632042153 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a8757871273 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757871273) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u551912243818 a8757871273 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a9160524457 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160524457) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_2310 RUPResearch.KernelBase.u551912243818 a9160524457 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a10771137193 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771137193) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3120 RUPResearch.KernelBase.u551911850602 a10771137193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a8623653545 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623653545 a42983391913 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983391913) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_1320 RUPResearch.KernelBase.u551912243818 a42983391913 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a146062607017 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062607017) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2310 RUPResearch.KernelBase.u551912243818 a146062607017 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8623653545 a558379467433 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379467433) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_3120 RUPResearch.KernelBase.u551911850602 a558379467433 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

#print axioms r143

end RUPResearch.KernelDominance7
