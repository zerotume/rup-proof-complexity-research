import KernelDominance8Data

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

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

theorem r0 : RobS (insert first (PHP 5 4)) 1 (↑a560526786560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a560526786560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a560526786560 a560526786562 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786562) ((2,3),true) ((3,2),false) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u133642 a560526786562 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a560526786560 a560526786562 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786562) ((2,3),true) ((3,2),false) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u133642 a560526786562 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786568 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786568) ((2,3),true) ((3,2),false) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u2099722 a560526786568 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786592 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786592) ((2,3),true) ((3,2),false) (good_php_transport p5_34012 p4_0321 RUPResearch.KernelBase.u2099722 a560526786592 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786688 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526786688) ((2,3),true) ((3,2),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u133642 a560526786688 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526787072 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526787072) ((2,3),true) ((3,2),false) (good_php_transport p5_34102 p4_0312 RUPResearch.KernelBase.u133642 a560526787072 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526788608 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526788608) ((2,3),true) ((3,2),false) (good_php_transport p5_34102 p4_0312 RUPResearch.KernelBase.u2099722 a560526788608 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526794752 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526794752) ((2,3),true) ((3,2),false) (good_php_transport p5_34102 p4_0321 RUPResearch.KernelBase.u2099722 a560526794752 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526819328 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526819328) ((2,3),true) ((3,2),false) (good_php_transport p5_34102 p4_3012 RUPResearch.KernelBase.u133642 a560526819328 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526917632 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526917632) ((2,3),true) ((3,2),false) (good_php_transport p5_34201 p4_0312 RUPResearch.KernelBase.u133642 a560526917632 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560527310848 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560527310848) ((2,3),true) ((3,2),false) (good_php_transport p5_34201 p4_0312 RUPResearch.KernelBase.u2099722 a560527310848 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560528883712 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560528883712) ((2,3),true) ((3,2),false) (good_php_transport p5_34201 p4_0321 RUPResearch.KernelBase.u2099722 a560528883712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560535175168 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535175168) ((3,2),false) ((4,1),false) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u133642 a560535175168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a560526786560 a664212613160 ((3,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((3,2),false) ((3,2),false) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a664212613160 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((3,2),false) ((3,2),false) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560526786560 a664212613160 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((3,2),false) ((3,2),false) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a560526786560 a664212613160 ((4,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((3,2),false) ((3,2),false) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

def a148874338850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a552046428160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

theorem r1 : RobS (insert first (PHP 5 4)) 1 (↑a2290614272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2290614272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2290614272 a2290614274 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614274) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u2099722 a2290614274 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2290614272 a2290614274 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614274) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u2099722 a2290614274 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614280 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614280) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u133642 a2290614280 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614304 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614304) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_1320 RUPResearch.KernelBase.u2099722 a2290614304 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614400 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614400) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_3102 RUPResearch.KernelBase.u133642 a2290614400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614784 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614784) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_1302 RUPResearch.KernelBase.u2099722 a2290614784 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290616320 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290616320) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_1302 RUPResearch.KernelBase.u133642 a2290616320 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290622464 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290622464) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_1320 RUPResearch.KernelBase.u2099722 a2290622464 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290647040 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290647040) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_3102 RUPResearch.KernelBase.u133642 a2290647040 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a148874338850 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a2290614272 a148874338850 ((2,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a2290614272 a148874338850 ((3,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a148874338850 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a10880548864 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10880548864) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u2099722 a10880548864 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a36650352640 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36650352640) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u133642 a36650352640 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a139729567744 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139729567744) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_1320 RUPResearch.KernelBase.u2099722 a139729567744 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a552046428160 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046428160) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_3102 RUPResearch.KernelBase.u133642 a552046428160 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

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

def a689785446560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r2 : RobS (insert first (PHP 5 4)) 1 (↑a168427520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a168427520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a168427520 a168427522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427522) ((2,3),true) ((3,2),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u133642 a168427522 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a168427520 a168427522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427522) ((2,3),true) ((3,2),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u133642 a168427522 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427528 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427528) ((2,3),true) ((3,2),false) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u133642 a168427528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427552) ((2,3),true) ((3,2),false) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u2099722 a168427552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427648) ((2,3),true) ((3,2),false) (good_php_transport p5_23014 p4_0132 RUPResearch.KernelBase.u2099722 a168427648 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168428032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168428032) ((2,3),true) ((3,2),false) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u133642 a168428032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168429568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168429568) ((2,3),true) ((3,2),false) (good_php_transport p5_23104 p4_1023 RUPResearch.KernelBase.u133642 a168429568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168435712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168435712) ((2,3),true) ((3,2),false) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u2099722 a168435712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168460288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168460288) ((2,3),true) ((3,2),false) (good_php_transport p5_23104 p4_0132 RUPResearch.KernelBase.u2099722 a168460288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427520 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a168427520 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a689785446560 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785446560) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u689889647210 a689785446560 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a688983285920 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,2),false) ((3,2),false) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a168427520 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a688983285920 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,2),false) ((3,2),false) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a689785446560 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785446560) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u689889647210 a689785446560 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a8758362112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362112) ((2,3),true) ((3,2),false) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u133642 a8758362112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a34528165888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34528165888) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u133642 a34528165888 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a137607380992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137607380992) ((2,3),true) ((3,2),false) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u2099722 a137607380992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a549924241408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549924241408) ((2,3),true) ((3,2),false) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u2099722 a549924241408 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

def a174593812520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a551945371648 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

theorem r3 : RobS (insert first (PHP 5 4)) 1 (↑a2189557760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2189557760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2189557760 a2189557762 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557762) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u133642 a2189557762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2189557760 a2189557762 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557762) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u133642 a2189557762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557768 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557768) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u2099722 a2189557768 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557792 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557792) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_0321 RUPResearch.KernelBase.u2099722 a2189557792 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557888 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557888) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u133642 a2189557888 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189558272 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189558272) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_0312 RUPResearch.KernelBase.u133642 a2189558272 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189559808 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189559808) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_0312 RUPResearch.KernelBase.u2099722 a2189559808 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189565952 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189565952) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_0321 RUPResearch.KernelBase.u2099722 a2189565952 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189590528 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189590528) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_3012 RUPResearch.KernelBase.u133642 a2189590528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a174593812520 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174593812520) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u689889647210 a174593812520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a174393272360 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((4,1),false) ((4,1),false) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a174393272360 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((4,1),false) ((4,1),false) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a174593812520 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174593812520) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u689889647210 a174593812520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a10779492352 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10779492352) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u133642 a10779492352 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a36549296128 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36549296128) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u2099722 a36549296128 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a139628511232 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139628511232) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_0321 RUPResearch.KernelBase.u2099722 a139628511232 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a551945371648 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945371648) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_3012 RUPResearch.KernelBase.u133642 a551945371648 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2281701512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false)}

def a2281702024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,1),false),((3,3),false)}

def a2281703560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,1),false),((3,3),false)}

def a2281709704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,1),false),((3,3),false)}

def a2281734280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,1),false),((3,3),false)}

def a2281832584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false),((3,3),false)}

def a2282225800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,1),false),((3,3),false)}

def a2283798664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,1),false),((3,3),false)}

def a2290090120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,1),false),((3,3),false)}

def a10871636104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a36641439880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139720654984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a148614816425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148866474650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a552037515400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false),((4,3),false)}

theorem r4 : RobS (insert first (PHP 5 4)) 1 (↑a2281701512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2281701512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701512 a148866474650 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((3,2),false) ((3,2),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701512 a148866474650 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((3,2),false) ((3,2),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a148614816425 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a2281702024 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281702024) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u2099722 a2281702024 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281703560 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281703560) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u133642 a2281703560 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281709704 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281709704) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u2099722 a2281709704 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281734280 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281734280) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_3102 RUPResearch.KernelBase.u133642 a2281734280 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281832584 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281832584) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_1302 RUPResearch.KernelBase.u2099722 a2281832584 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2282225800 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2282225800) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_1302 RUPResearch.KernelBase.u133642 a2282225800 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2283798664 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2283798664) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_1320 RUPResearch.KernelBase.u2099722 a2283798664 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2290090120 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290090120) ((3,2),false) ((4,1),false) (good_php_transport p5_03214 p4_3102 RUPResearch.KernelBase.u133642 a2290090120 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a148614816425 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a148866474650 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((3,2),false) ((3,2),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a10871636104 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10871636104) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u2099722 a10871636104 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a36641439880 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36641439880) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u133642 a36641439880 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a139720654984 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720654984) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u2099722 a139720654984 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a552037515400 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552037515400) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_3102 RUPResearch.KernelBase.u133642 a552037515400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2181038210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false)}

def a2181038722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,0),false),((3,3),false)}

def a2181040258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,0),false),((3,3),false)}

def a2181046402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,0),false),((3,3),false)}

def a2181070978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,0),false),((3,3),false)}

def a2181169282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181562498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false),((3,3),false)}

def a2183135362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,0),false),((3,3),false)}

def a2189426818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,0),false),((3,3),false)}

def a10770972802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a36540776578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a139619991682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false),((4,2),false)}

def a174385014950 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174586341530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a551936852098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false),((4,3),false)}

theorem r5 : RobS (insert first (PHP 5 4)) 1 (↑a2181038210 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2181038210 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038210 a174586341530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((3,2),false) ((3,2),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a174586341530 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((3,2),false) ((3,2),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a174385014950 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385014950) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u689889647210 a174385014950 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a2181038722 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181038722) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u133642 a2181038722 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181040258 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181040258) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u2099722 a2181040258 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181046402 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181046402) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_0321 RUPResearch.KernelBase.u2099722 a2181046402 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181070978 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181070978) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_3012 RUPResearch.KernelBase.u133642 a2181070978 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181169282 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181169282) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u133642 a2181169282 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181562498 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181562498) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u2099722 a2181562498 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2183135362 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183135362) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_0321 RUPResearch.KernelBase.u2099722 a2183135362 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2189426818 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189426818) ((3,2),false) ((4,1),false) (good_php_transport p5_03214 p4_3012 RUPResearch.KernelBase.u133642 a2189426818 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a174385014950 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385014950) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u689889647210 a174385014950 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a174586341530 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((3,2),false) ((3,2),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a10770972802 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10770972802) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u133642 a10770972802 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a36540776578 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36540776578) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u2099722 a36540776578 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a139619991682 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139619991682) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_0321 RUPResearch.KernelBase.u2099722 a139619991682 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a551936852098 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551936852098) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_3012 RUPResearch.KernelBase.u133642 a551936852098 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a167772170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false)}

def a167772682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,0),false),((3,1),false)}

def a167903242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a168296458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a169869322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a8757706762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a34527510538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606725642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923586058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,3),false)}

def a688983679130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

theorem r6 : RobS (insert first (PHP 5 4)) 1 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772170 a688983679130 (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,2),false) ((3,2),false) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a167772170 a688983679130 ((0,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,2),false) ((3,2),false) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,2),false) ((3,2),false) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167772682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167772682) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u133642 a167772682 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167774218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167774218) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_1023 RUPResearch.KernelBase.u133642 a167774218 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167780362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167780362) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2099722 a167780362 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167804938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167804938) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_0132 RUPResearch.KernelBase.u2099722 a167804938 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167903242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167903242) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u133642 a167903242 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a168296458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168296458) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_1023 RUPResearch.KernelBase.u133642 a168296458 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a169869322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a169869322) ((2,3),true) ((3,2),false) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2099722 a169869322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a176160778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176160778) ((3,2),false) ((4,1),false) (good_php_transport p5_03214 p4_0132 RUPResearch.KernelBase.u2099722 a176160778 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,2),false) ((3,2),false) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a167772170 a688983679130 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,2),false) ((3,2),false) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a8757706762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757706762) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u133642 a8757706762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a34527510538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34527510538) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u133642 a34527510538 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a137606725642 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606725642) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2099722 a137606725642 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a549923586058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923586058) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u2099722 a549923586058 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r7 : RobS (insert first (PHP 5 4)) 1 (↑a2621480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2621480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621480 a560537895530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621480 a560537895530 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a2621480 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a560533766825 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2621992) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u2099722 a2621992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2623528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2623528) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u133642 a2623528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2629672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2629672) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_2103 RUPResearch.KernelBase.u133642 a2629672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2654248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2654248) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_1230 RUPResearch.KernelBase.u2099722 a2654248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a560533766825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621480 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a2621480 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a560537895530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a36175912 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36175912) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u2099722 a36175912 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a136839208 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136839208) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u133642 a136839208 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a539492392 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539492392) ((3,2),false) ((3,2),false) (good_php_transport p5_02314 p4_2103 RUPResearch.KernelBase.u133642 a539492392 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2150105128 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2150105128) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u2099722 a2150105128 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a8592556072 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592556072) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u2099722 a8592556072 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a34362359848 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34362359848) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u133642 a34362359848 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a137441574952 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441574952) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_2103 RUPResearch.KernelBase.u133642 a137441574952 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a549758435368 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758435368) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u2099722 a549758435368 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a8913032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,1),false),((2,3),false)}

def a8915080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false)}

def a8921224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,1),false),((2,3),false)}

def a8945800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,1),false),((2,3),false)}

def a42467464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,0),false)}

def a143130760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,1),false)}

def a545783944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,2),false)}

def a2156396680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,3),false)}

def a8598847624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,0),false)}

def a34368651400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,1),false)}

def a137447866504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,2),false)}

def a146609414825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146610397850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a549764726920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,3),false)}

theorem r8 : RobS (insert first (PHP 5 4)) 1 (↑a8913032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8913032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8913032 a146610397850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8913032 a146610397850 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a146609414825 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a8913544 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8913544) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u2099722 a8913544 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8915080 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8915080) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u133642 a8915080 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8921224 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8921224) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_1320 RUPResearch.KernelBase.u2099722 a8921224 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8945800 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8945800) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_3102 RUPResearch.KernelBase.u133642 a8945800 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a146609414825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a146610397850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a42467464 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42467464) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u2099722 a42467464 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a143130760 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a143130760) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u133642 a143130760 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a545783944 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545783944) ((3,2),false) ((3,2),false) (good_php_transport p5_02314 p4_1320 RUPResearch.KernelBase.u2099722 a545783944 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a2156396680 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156396680) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_3102 RUPResearch.KernelBase.u133642 a2156396680 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8598847624 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598847624) ((3,2),false) ((4,1),false) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u2099722 a8598847624 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a34368651400 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368651400) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u133642 a34368651400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a137447866504 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447866504) ((3,2),false) ((4,1),false) (good_php_transport p5_02413 p4_1320 RUPResearch.KernelBase.u2099722 a137447866504 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a549764726920 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764726920) ((3,2),false) ((4,1),false) (good_php_transport p5_02413 p4_3102 RUPResearch.KernelBase.u133642 a549764726920 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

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

theorem r9 : RobS (insert first (PHP 5 4)) 1 (↑a655370 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a655370 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655370 a689889255530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889255530) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u689889647210 a689889255530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655370 a655370 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a655370 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a689889255530 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889255530) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u689889647210 a689889255530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a689886109850 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a655882 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655882) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u133642 a655882 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a657418 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a657418) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_1023 RUPResearch.KernelBase.u133642 a657418 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a663562 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663562) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2099722 a663562 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a688138 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688138) ((2,3),true) ((3,2),false) (good_php_transport p5_02134 p4_0132 RUPResearch.KernelBase.u2099722 a688138 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a655370 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a655370 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a689886109850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a689889255530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689889255530) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u689889647210 a689889255530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a34209802 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34209802) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u133642 a34209802 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a134873098 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134873098) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u133642 a134873098 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a537526282 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537526282) ((3,2),false) ((3,2),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u2099722 a537526282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a2148139018 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2148139018) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u2099722 a2148139018 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a8590589962 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590589962) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u133642 a8590589962 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a34360393738 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34360393738) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u133642 a34360393738 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a137439608842 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439608842) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2099722 a137439608842 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a549756469258 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756469258) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u2099722 a549756469258 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a8519810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false)}

def a8520322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,0),false),((2,3),false)}

def a8528002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,3),false)}

def a42074242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,0),false)}

def a142737538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,1),false)}

def a545390722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,2),false)}

def a2156003458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,3),false)}

def a8598454402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,0),false)}

def a34368258178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,1),false)}

def a137447473282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,2),false)}

def a172479883430 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172480669850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a549764333698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,3),false)}

theorem r10 : RobS (insert first (PHP 5 4)) 1 (↑a8519810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8519810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519810 a172480669850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519810 a8519810 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a172480669850 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a172479883430 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a8520322 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8520322) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u133642 a8520322 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8521858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8521858) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u2099722 a8521858 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8528002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8528002) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_0321 RUPResearch.KernelBase.u2099722 a8528002 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8552578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8552578) ((3,2),false) ((4,1),false) (good_php_transport p5_02134 p4_3012 RUPResearch.KernelBase.u133642 a8552578 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a172479883430 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((3,2),false) ((3,2),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a172480669850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((3,2),false) ((3,2),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a42074242 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42074242) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u133642 a42074242 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a142737538 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142737538) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u2099722 a142737538 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a545390722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545390722) ((3,2),false) ((3,2),false) (good_php_transport p5_02314 p4_0321 RUPResearch.KernelBase.u2099722 a545390722 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a2156003458 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156003458) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_3012 RUPResearch.KernelBase.u133642 a2156003458 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8598454402 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598454402) ((3,2),false) ((4,1),false) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u133642 a8598454402 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a34368258178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368258178) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u2099722 a34368258178 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a137447473282 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447473282) ((3,2),false) ((4,1),false) (good_php_transport p5_02413 p4_0321 RUPResearch.KernelBase.u2099722 a137447473282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a549764333698 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764333698) ((3,2),false) ((4,1),false) (good_php_transport p5_02413 p4_3012 RUPResearch.KernelBase.u133642 a549764333698 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a137473032320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473034368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473040512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473065088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473163392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137475129472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,0),false),((4,2),false)}

def a137481420928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137607250048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a138009903232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a139620515968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a146062966912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a171832770688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,1),false),((4,2),false)}

def a687228846208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r11 : RobS (insert first (PHP 5 4)) 1 (↑a137473032320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137473032320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137473032320 a137473032322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032322) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_0312 RUPResearch.KernelBase.u2149581322 a137473032322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137473032320 a137473032322 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032322) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_0312 RUPResearch.KernelBase.u2149581322 a137473032322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032328 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032328) ((2,3),true) ((3,2),false) (good_php_transport p5_02341 p4_1302 RUPResearch.KernelBase.u2149581322 a137473032328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032352 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032352) ((2,3),true) ((3,2),false) (good_php_transport p5_04321 p4_2301 RUPResearch.KernelBase.u2149581322 a137473032352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137473032832 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032832) ((2,3),true) ((3,2),false) (good_php_transport p5_13240 p4_0123 RUPResearch.KernelBase.u550293209602 a137473032832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473034368 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473034368) ((2,3),true) ((3,2),false) (good_php_transport p5_12340 p4_1023 RUPResearch.KernelBase.u550293209602 a137473034368 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473040512 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473040512) ((2,3),true) ((3,2),false) (good_php_transport p5_14320 p4_2013 RUPResearch.KernelBase.u550293209602 a137473040512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473065088 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473065088) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u550293209602 a137473065088 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473163392 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473163392) ((2,3),true) ((3,2),false) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u2149581322 a137473163392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137475129472 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137475129472) ((2,3),true) ((3,2),false) (good_php_transport p5_24301 p4_2103 RUPResearch.KernelBase.u2149581322 a137475129472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137481420928 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481420928) ((3,2),false) ((4,1),false) (good_php_transport p5_20341 p4_3102 RUPResearch.KernelBase.u2149581322 a137481420928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137607250048 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137607250048) ((2,3),true) ((3,2),false) (good_php_transport p5_32401 p4_1023 RUPResearch.KernelBase.u2149581322 a137607250048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a138009903232 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138009903232) ((3,2),false) ((3,2),false) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u2149581322 a138009903232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a139620515968 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620515968) ((2,3),true) ((3,2),false) (good_php_transport p5_30241 p4_3012 RUPResearch.KernelBase.u2149581322 a139620515968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a146062966912 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062966912) ((2,3),true) ((3,2),false) (good_php_transport p5_43201 p4_0213 RUPResearch.KernelBase.u2149581322 a146062966912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a171832770688 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171832770688) ((4,1),false) ((4,1),false) (good_php_transport p5_42301 p4_1203 RUPResearch.KernelBase.u2149581322 a171832770688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a687228846208 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228846208) ((2,3),true) ((3,2),false) (good_php_transport p5_40321 p4_3201 RUPResearch.KernelBase.u2149581322 a687228846208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137573302400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573304448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573310592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573335168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573826688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575399552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a137581691008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137606856832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a138110173312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720786048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a146163236992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a171933040768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a687329116288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r12 : RobS (insert first (PHP 5 4)) 1 (↑a137573302400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137573302400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573302400 a137573302402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302402) ((2,3),true) ((3,2),false) (good_php_transport p5_02341 p4_0312 RUPResearch.KernelBase.u2149581322 a137573302402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573302400 a137573302402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302402) ((2,3),true) ((3,2),false) (good_php_transport p5_02341 p4_0312 RUPResearch.KernelBase.u2149581322 a137573302402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302408 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302408) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_1302 RUPResearch.KernelBase.u2149581322 a137573302408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302432) ((2,3),true) ((3,2),false) (good_php_transport p5_04231 p4_2301 RUPResearch.KernelBase.u2149581322 a137573302432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a137573302912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302912) ((2,3),true) ((3,2),false) (good_php_transport p5_12340 p4_0123 RUPResearch.KernelBase.u550293209602 a137573302912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573304448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573304448) ((2,3),true) ((3,2),false) (good_php_transport p5_13240 p4_1023 RUPResearch.KernelBase.u550293209602 a137573304448 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573310592 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573310592) ((2,3),true) ((3,2),false) (good_php_transport p5_14230 p4_2013 RUPResearch.KernelBase.u550293209602 a137573310592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573335168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335168) ((2,3),true) ((3,2),false) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u550293209602 a137573335168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a137573826688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573826688) ((2,3),true) ((3,2),false) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u2149581322 a137573826688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137575399552 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137575399552) ((2,3),true) ((3,2),false) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u2149581322 a137575399552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137581691008 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581691008) ((3,2),false) ((4,1),false) (good_php_transport p5_20341 p4_3012 RUPResearch.KernelBase.u2149581322 a137581691008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137606856832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606856832) ((2,3),true) ((3,2),false) (good_php_transport p5_32401 p4_0123 RUPResearch.KernelBase.u2149581322 a137606856832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a138110173312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110173312) ((3,2),false) ((3,2),false) (good_php_transport p5_34201 p4_2103 RUPResearch.KernelBase.u2149581322 a138110173312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a139720786048 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720786048) ((2,3),true) ((3,2),false) (good_php_transport p5_30241 p4_3102 RUPResearch.KernelBase.u2149581322 a139720786048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a146163236992 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163236992) ((2,3),true) ((3,2),false) (good_php_transport p5_42301 p4_0213 RUPResearch.KernelBase.u2149581322 a146163236992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a171933040768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933040768) ((4,1),false) ((4,1),false) (good_php_transport p5_43201 p4_1203 RUPResearch.KernelBase.u2149581322 a171933040768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a687329116288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687329116288) ((2,3),true) ((3,2),false) (good_php_transport p5_40231 p4_3201 RUPResearch.KernelBase.u2149581322 a687329116288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549791465480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791467528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791473672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791498248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791596552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791989768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549799854088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a549925683208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550328336392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a551938949128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a558381400072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a584151203848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,1),false),((4,3),false)}

def a687230418952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r13 : RobS (insert first (PHP 5 4)) 1 (↑a549791465480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549791465480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549791465480 a549791465482 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465482) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u2149581322 a549791465482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549791465480 a549791465482 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465482) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u2149581322 a549791465482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549791465512 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465512) ((2,3),true) ((3,2),false) (good_php_transport p5_02341 p4_2103 RUPResearch.KernelBase.u2149581322 a549791465512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465608 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465608) ((2,3),true) ((3,2),false) (good_php_transport p5_04321 p4_3102 RUPResearch.KernelBase.u2149581322 a549791465608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465992) ((2,3),true) ((3,2),false) (good_php_transport p5_13024 p4_0123 RUPResearch.KernelBase.u550293209602 a549791465992 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791467528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791467528) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u550293209602 a549791467528 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791473672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791473672) ((2,3),true) ((3,2),false) (good_php_transport p5_12304 p4_2013 RUPResearch.KernelBase.u550293209602 a549791473672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791498248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791498248) ((2,3),true) ((3,2),false) (good_php_transport p5_14302 p4_3012 RUPResearch.KernelBase.u550293209602 a549791498248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791596552 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791596552) ((2,3),true) ((3,2),false) (good_php_transport p5_23041 p4_0213 RUPResearch.KernelBase.u2149581322 a549791596552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791989768 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791989768) ((2,3),true) ((3,2),false) (good_php_transport p5_20341 p4_1203 RUPResearch.KernelBase.u2149581322 a549791989768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549799854088 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549799854088) ((3,2),false) ((4,1),false) (good_php_transport p5_24301 p4_3201 RUPResearch.KernelBase.u2149581322 a549799854088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549925683208 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549925683208) ((2,3),true) ((3,2),false) (good_php_transport p5_30241 p4_1023 RUPResearch.KernelBase.u2149581322 a549925683208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a550328336392 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550328336392) ((3,2),false) ((3,2),false) (good_php_transport p5_32041 p4_2013 RUPResearch.KernelBase.u2149581322 a550328336392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a551938949128 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551938949128) ((2,3),true) ((3,2),false) (good_php_transport p5_34021 p4_3012 RUPResearch.KernelBase.u2149581322 a551938949128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a558381400072 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558381400072) ((2,3),true) ((3,2),false) (good_php_transport p5_43021 p4_0312 RUPResearch.KernelBase.u2149581322 a558381400072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a584151203848 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584151203848) ((4,1),false) ((4,1),false) (good_php_transport p5_40321 p4_1302 RUPResearch.KernelBase.u2149581322 a584151203848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a687230418952 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687230418952) ((2,3),true) ((3,2),false) (good_php_transport p5_42301 p4_2301 RUPResearch.KernelBase.u2149581322 a687230418952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r14 : RobS (insert first (PHP 5 4)) 1 (↑a139586568200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586568200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586568200 a139586568202 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568202) ((2,3),true) ((3,2),false) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u2149581322 a139586568202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586568200 a139586568202 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568202) ((2,3),true) ((3,2),false) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u2149581322 a139586568202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a139586568232 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568232) ((2,3),true) ((3,2),false) (good_php_transport p5_04231 p4_2103 RUPResearch.KernelBase.u2149581322 a139586568232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568328 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568328) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_3102 RUPResearch.KernelBase.u2149581322 a139586568328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568712 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568712) ((2,3),true) ((3,2),false) (good_php_transport p5_12043 p4_0123 RUPResearch.KernelBase.u550293209602 a139586568712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586570248 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586570248) ((2,3),true) ((3,2),false) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u550293209602 a139586570248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586576392 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586576392) ((2,3),true) ((3,2),false) (good_php_transport p5_14203 p4_2013 RUPResearch.KernelBase.u550293209602 a139586576392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586600968 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586600968) ((2,3),true) ((3,2),false) (good_php_transport p5_13204 p4_3012 RUPResearch.KernelBase.u550293209602 a139586600968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a139587092488 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139587092488) ((2,3),true) ((3,2),false) (good_php_transport p5_20431 p4_1023 RUPResearch.KernelBase.u2149581322 a139587092488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139588665352 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588665352) ((2,3),true) ((3,2),false) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u2149581322 a139588665352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139594956808 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594956808) ((3,2),false) ((4,1),false) (good_php_transport p5_23041 p4_3012 RUPResearch.KernelBase.u2149581322 a139594956808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139620122632 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620122632) ((2,3),true) ((3,2),false) (good_php_transport p5_32041 p4_0312 RUPResearch.KernelBase.u2149581322 a139620122632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139720785928 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720785928) ((2,3),true) ((3,2),false) (good_php_transport p5_30241 p4_1302 RUPResearch.KernelBase.u2149581322 a139720785928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a140123439112 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123439112) ((3,2),false) ((3,2),false) (good_php_transport p5_34201 p4_2301 RUPResearch.KernelBase.u2149581322 a140123439112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a148176502792 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176502792) ((2,3),true) ((3,2),false) (good_php_transport p5_42031 p4_0213 RUPResearch.KernelBase.u2149581322 a148176502792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a173946306568 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946306568) ((4,1),false) ((4,1),false) (good_php_transport p5_40231 p4_1203 RUPResearch.KernelBase.u2149581322 a173946306568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a689342382088 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342382088) ((2,3),true) ((3,2),false) (good_php_transport p5_43201 p4_3201 RUPResearch.KernelBase.u2149581322 a689342382088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137480896520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480897032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480898568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480904712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480929288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,0),false),((4,2),false)}

def a137481027592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137481420808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137482993672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137615114248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138017767432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a139628380168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,3),false),((4,2),false)}

def a146070831112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a171840634888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a687236710408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r15 : RobS (insert first (PHP 5 4)) 1 (↑a137480896520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137480896520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137480896520 a137480896522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896522) ((3,2),false) ((4,1),false) (good_php_transport p5_03421 p4_0123 RUPResearch.KernelBase.u2149581322 a137480896522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137480896520 a137480896522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896522) ((3,2),false) ((4,1),false) (good_php_transport p5_03421 p4_0123 RUPResearch.KernelBase.u2149581322 a137480896522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137480896552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896552) ((3,2),false) ((4,1),false) (good_php_transport p5_04321 p4_2103 RUPResearch.KernelBase.u2149581322 a137480896552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896648) ((3,2),false) ((4,1),false) (good_php_transport p5_02341 p4_3102 RUPResearch.KernelBase.u2149581322 a137480896648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480897032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480897032) ((3,2),false) ((4,1),false) (good_php_transport p5_13042 p4_0123 RUPResearch.KernelBase.u550293209602 a137480897032 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480898568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480898568) ((3,2),false) ((4,1),false) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u550293209602 a137480898568 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480904712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480904712) ((3,2),false) ((4,1),false) (good_php_transport p5_14302 p4_2013 RUPResearch.KernelBase.u550293209602 a137480904712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480929288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480929288) ((3,2),false) ((4,1),false) (good_php_transport p5_12304 p4_3012 RUPResearch.KernelBase.u550293209602 a137480929288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137481027592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481027592) ((3,2),false) ((4,1),false) (good_php_transport p5_23041 p4_0312 RUPResearch.KernelBase.u2149581322 a137481027592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137481420808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481420808) ((3,2),false) ((4,1),false) (good_php_transport p5_20341 p4_1302 RUPResearch.KernelBase.u2149581322 a137481420808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137482993672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137482993672) ((3,2),false) ((4,1),false) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u2149581322 a137482993672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137615114248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137615114248) ((3,2),false) ((4,1),false) (good_php_transport p5_30421 p4_1023 RUPResearch.KernelBase.u2149581322 a137615114248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a138017767432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138017767432) ((3,2),false) ((3,2),false) (good_php_transport p5_34021 p4_2013 RUPResearch.KernelBase.u2149581322 a138017767432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a139628380168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139628380168) ((3,2),false) ((4,1),false) (good_php_transport p5_32041 p4_3012 RUPResearch.KernelBase.u2149581322 a139628380168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a146070831112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146070831112) ((3,2),false) ((4,1),false) (good_php_transport p5_43021 p4_0213 RUPResearch.KernelBase.u2149581322 a146070831112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a171840634888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171840634888) ((4,1),false) ((4,1),false) (good_php_transport p5_40321 p4_1203 RUPResearch.KernelBase.u2149581322 a171840634888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a687236710408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687236710408) ((3,2),false) ((4,1),false) (good_php_transport p5_42301 p4_3201 RUPResearch.KernelBase.u2149581322 a687236710408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

#print axioms r15

end RUPResearch.KernelDominance8
