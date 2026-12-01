import KernelDominance6Node9

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a551912243306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912243818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912245354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912251498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a560535798378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r160 : RobS (insert first (PHP 5 4)) 1 (↑a551912243306 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551912243306 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551912243306 a551912243818 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912243818) ((3,2),true) ((4,1),true) RUPResearch.KernelBase.good551912243818 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551912243306 a551912243306 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a551912243818 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912243818) ((3,2),true) ((4,1),true) RUPResearch.KernelBase.good551912243818 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912245354 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912245354) ((3,2),true) ((4,1),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u551911850602 a551912245354 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912251498 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551912251498) ((3,2),true) ((4,1),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u551912243818 a551912251498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551912243306 a560535798378 ((2,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535798378) ((3,2),true) ((4,1),true) (good_php_transport p5_01324 p4_0213 u561055433322 a560535798378 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a560537895530 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a551945797738 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945797738) ((3,2),true) ((4,1),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u551912243818 a551945797738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a552046461034 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046461034) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u551911850602 a552046461034 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a552449114218 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552449114218) ((4,1),true) ((4,2),true) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u551912243818 a552449114218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551912243306 a560502177898 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560502177898) ((3,2),true) ((4,1),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u551912243818 a560502177898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a586271981674 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271981674) ((3,2),true) ((4,2),true) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u551911850602 a586271981674 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a689351196778 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689351196778) ((3,2),true) ((4,1),true) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u551912243818 a689351196778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551912243306 a551912243306 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137978454170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978454682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978456218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978486938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r161 : RobS (insert first (PHP 5 4)) 1 (↑a137978454170 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a137978454170 a146610397850 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a138012008602 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138012008602) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_0132 RUPResearch.KernelBase.u551912243818 a138012008602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a138112671898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112671898) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1032 RUPResearch.KernelBase.u551911850602 a138112671898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a140125937818 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125937818) ((2,3),true) ((4,1),true) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u551912243818 a140125937818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a146568388762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146568388762) ((2,3),true) ((3,3),true) (good_php_transport p5_04213 p4_0132 RUPResearch.KernelBase.u551912243818 a146568388762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a172338192538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172338192538) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_1032 RUPResearch.KernelBase.u551911850602 a172338192538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978454170 a137978454170 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978454170 a687734268058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687734268058) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u551912243818 a687734268058 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a137985925154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985925666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985927202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985957922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a172479883302 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r162 : RobS (insert first (PHP 5 4)) 1 (↑a137985925154 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137985925154 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137985925154 a172479883302 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883302) ((3,3),true) ((4,3),true) (good_php_transport p5_21304 p4_1302 u561055433322 a172479883302 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137985925154 a172479883302 ((0,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883302) ((3,3),true) ((4,3),true) (good_php_transport p5_21304 p4_1302 u561055433322 a172479883302 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a172479883430 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((3,3),true) ((4,3),true) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925666 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985925666) ((3,3),true) ((4,1),true) (good_php_transport p5_20134 p4_0132 RUPResearch.KernelBase.u551911850602 a137985925666 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985927202 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985927202) ((3,3),true) ((4,1),true) (good_php_transport p5_20134 p4_0132 RUPResearch.KernelBase.u551912243818 a137985927202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a137985957922 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137985957922) ((3,3),true) ((4,1),true) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u551912243818 a137985957922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137985925154 a137985925154 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a138019479586 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138019479586) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551911850602 a138019479586 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a138120142882 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138120142882) ((3,3),true) ((4,1),true) (good_php_transport p5_20314 p4_0132 RUPResearch.KernelBase.u551912243818 a138120142882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a140133408802 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133408802) ((4,1),true) ((4,3),true) (good_php_transport p5_20314 p4_0312 RUPResearch.KernelBase.u551912243818 a140133408802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a146575859746 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575859746) ((3,3),true) ((4,1),true) (good_php_transport p5_20413 p4_0132 RUPResearch.KernelBase.u551911850602 a146575859746 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a172345663522 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345663522) ((3,3),true) ((4,3),true) (good_php_transport p5_20413 p4_0132 RUPResearch.KernelBase.u551912243818 a172345663522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137985925154 a137985925154 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925154 a687741739042 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739042) ((3,3),true) ((4,1),true) (good_php_transport p5_20413 p4_0312 RUPResearch.KernelBase.u551912243818 a687741739042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a551911850090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911850602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911852138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911858282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a586406070378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r163 : RobS (insert first (PHP 5 4)) 1 (↑a551911850090 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551911850090 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911850090 a551911850602 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911850602) ((3,2),true) ((4,1),true) RUPResearch.KernelBase.good551911850602 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911850090 a551911850090 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551911850602 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911850602) ((3,2),true) ((4,1),true) RUPResearch.KernelBase.good551911850602 (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911852138 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911852138) ((3,2),true) ((4,1),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u551912243818 a551911852138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911858282 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551911858282) ((3,2),true) ((4,1),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u551912243818 a551911858282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911850090 a586406070378 ((2,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586406070378) ((3,2),true) ((4,2),true) (good_php_transport p5_01324 p4_1203 u561055433322 a586406070378 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a586408167530 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((3,2),true) ((4,2),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a551945404522 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945404522) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551911850602 a551945404522 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a552046067818 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046067818) ((3,2),true) ((4,1),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551912243818 a552046067818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a552448721002 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552448721002) ((4,1),true) ((4,2),true) (good_php_transport p5_02314 p4_0213 RUPResearch.KernelBase.u551912243818 a552448721002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911850090 a560501784682 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501784682) ((3,2),true) ((4,1),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u551911850602 a560501784682 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a586271588458 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586271588458) ((3,2),true) ((4,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u551912243818 a586271588458 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a689350803562 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689350803562) ((3,2),true) ((4,1),true) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u551912243818 a689350803562 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551911850090 a551911850090 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137978060954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978061466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978063002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978093722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r164 : RobS (insert first (PHP 5 4)) 1 (↑a137978060954 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a137978060954 a172480669850 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((3,3),true) ((4,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a138011615386 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011615386) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u551911850602 a138011615386 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a138112278682 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112278682) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u551912243818 a138112278682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a140125544602 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140125544602) ((2,3),true) ((4,1),true) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u551912243818 a140125544602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a146567995546 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567995546) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u551911850602 a146567995546 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a172337799322 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172337799322) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u551912243818 a172337799322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137978060954 a137978060954 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137978060954 a687733874842 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687733874842) ((2,3),true) ((3,3),true) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u551912243818 a687733874842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a34111520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,0),false)}

def a34111522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false),((3,0),false)}

def a34111528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false),((3,0),false)}

def a34111648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,1),false),((3,0),false)}

def a34112032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,1),false),((3,0),false)}

def a34113568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,1),false),((3,0),false)}

def a34119712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,1),false),((3,0),false)}

def a34242592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false)}

def a36208672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,2),false),((3,0),false)}

def a42500128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false)}

def a168329248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,0),false),((3,1),false)}

def a570982432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,0),false),((3,2),false)}

def a2181595168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,0),false),((3,3),false)}

def a137473064992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

theorem r165 : RobS (insert first (PHP 5 4)) 1 (↑a34111520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34111520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34111520 a34111522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34111522) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u2149581322 a34111522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34111520 a34111522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34111522) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u2149581322 a34111522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34111528 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34111528) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u2149581322 a34111528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34111520 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34111520 a34111648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34111648) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3201 RUPResearch.KernelBase.u2149581322 a34111648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34112032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34112032) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_0312 RUPResearch.KernelBase.u2149581322 a34112032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34113568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34113568) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_1302 RUPResearch.KernelBase.u2149581322 a34113568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34119712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34119712) ((2,3),true) ((3,2),true) (good_php_transport p5_10324 p4_2301 RUPResearch.KernelBase.u2149581322 a34119712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34111520 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34111520 a34242592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34242592) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u2149581322 a34242592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34111520 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34111520 a36208672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36208672) ((2,3),true) ((3,2),true) (good_php_transport p5_20314 p4_2103 RUPResearch.KernelBase.u2149581322 a36208672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a42500128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42500128) ((3,2),true) ((3,3),true) (good_php_transport p5_21304 p4_3102 RUPResearch.KernelBase.u2149581322 a42500128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34111520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34111520 a168329248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168329248) ((2,3),true) ((3,2),true) (good_php_transport p5_32014 p4_1023 RUPResearch.KernelBase.u2149581322 a168329248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a570982432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570982432) ((2,3),true) ((3,3),true) (good_php_transport p5_30214 p4_2013 RUPResearch.KernelBase.u2149581322 a570982432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a2181595168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181595168) ((2,3),true) ((3,2),true) (good_php_transport p5_31204 p4_3012 RUPResearch.KernelBase.u2149581322 a2181595168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a8624046112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8624046112) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u550293209602 a8624046112 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a34393849888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34393849888) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_1023 RUPResearch.KernelBase.u550293209602 a34393849888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a137473064992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473064992) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_2013 RUPResearch.KernelBase.u550293209602 a137473064992 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34111520 a549789925408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789925408) ((2,3),true) ((3,2),true) (good_php_transport p5_14320 p4_3012 RUPResearch.KernelBase.u550293209602 a549789925408 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a35684360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false)}

def a35684362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false),((3,0),false)}

def a35684392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,2),false),((3,0),false)}

def a35684488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false),((3,0),false)}

def a35684872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,2),false),((3,0),false)}

def a35686408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,2),false),((3,0),false)}

def a35692552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false)}

def a35815432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false)}

def a36208648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,2),false),((3,0),false)}

def a44072968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false)}

def a169902088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((3,1),false)}

def a572555272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((3,2),false)}

def a2183168008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((3,3),false)}

def a34395422728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,1),false)}

theorem r166 : RobS (insert first (PHP 5 4)) 1 (↑a35684360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a35684360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35684360 a35684362 (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684362) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2149581322 a35684362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35684360 a35684362 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684362) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2149581322 a35684362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a35684392 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684392) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_2103 RUPResearch.KernelBase.u2149581322 a35684392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684488 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684488) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3102 RUPResearch.KernelBase.u2149581322 a35684488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684872 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35684872) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_0312 RUPResearch.KernelBase.u2149581322 a35684872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35686408 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35686408) ((2,3),true) ((3,2),true) (good_php_transport p5_10324 p4_1302 RUPResearch.KernelBase.u2149581322 a35686408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35692552 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35692552) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_2301 RUPResearch.KernelBase.u2149581322 a35692552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a35815432 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35815432) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u2149581322 a35815432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a36208648 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36208648) ((2,3),true) ((3,2),true) (good_php_transport p5_20314 p4_1203 RUPResearch.KernelBase.u2149581322 a36208648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a44072968 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44072968) ((3,2),true) ((3,3),true) (good_php_transport p5_21304 p4_3201 RUPResearch.KernelBase.u2149581322 a44072968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a35684360 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35684360 a169902088 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a169902088) ((2,3),true) ((3,2),true) (good_php_transport p5_30214 p4_1023 RUPResearch.KernelBase.u2149581322 a169902088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a572555272 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572555272) ((2,3),true) ((3,3),true) (good_php_transport p5_32014 p4_2013 RUPResearch.KernelBase.u2149581322 a572555272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a2183168008 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183168008) ((2,3),true) ((3,2),true) (good_php_transport p5_31024 p4_3012 RUPResearch.KernelBase.u2149581322 a2183168008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a8625618952 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8625618952) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_0123 RUPResearch.KernelBase.u550293209602 a8625618952 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a34395422728 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395422728) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_1023 RUPResearch.KernelBase.u550293209602 a34395422728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a137474637832 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137474637832) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u550293209602 a137474637832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a35684360 a549791498248 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791498248) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_3012 RUPResearch.KernelBase.u550293209602 a549791498248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a134381600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false)}

def a134381602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,0),false),((3,1),false)}

def a134381608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false),((3,1),false)}

def a134381728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,0),false),((3,1),false)}

def a134382112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,0),false),((3,1),false)}

def a134383648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,0),false),((3,1),false)}

def a134389792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((3,1),false)}

def a134905888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,1),false),((3,1),false)}

def a136478752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,2),false),((3,1),false)}

def a142770208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,3),false),((3,1),false)}

def a167936032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false)}

def a671252512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false),((3,2),false)}

def a2281865248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false),((3,3),false)}

def a137573335072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

theorem r167 : RobS (insert first (PHP 5 4)) 1 (↑a134381600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a134381600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134381600 a134381602 (by decide +kernel) (good_php_insert_witness (C := first) (U := a134381602) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0213 RUPResearch.KernelBase.u2149581322 a134381602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134381600 a134381602 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134381602) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0213 RUPResearch.KernelBase.u2149581322 a134381602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a134381608 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134381608) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u2149581322 a134381608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a134381600 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134381600 a134381728 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134381728) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_3201 RUPResearch.KernelBase.u2149581322 a134381728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a134382112 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134382112) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_0312 RUPResearch.KernelBase.u2149581322 a134382112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a134383648 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134383648) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_1302 RUPResearch.KernelBase.u2149581322 a134383648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a134389792 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134389792) ((2,3),true) ((3,2),true) (good_php_transport p5_10234 p4_2301 RUPResearch.KernelBase.u2149581322 a134389792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a134381600 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134381600 a134381600 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134381600 a134905888 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134905888) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u2149581322 a134905888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a136478752 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136478752) ((2,3),true) ((3,2),true) (good_php_transport p5_20314 p4_2013 RUPResearch.KernelBase.u2149581322 a136478752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a142770208 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142770208) ((3,2),true) ((3,3),true) (good_php_transport p5_21304 p4_3012 RUPResearch.KernelBase.u2149581322 a142770208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a167936032 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167936032) ((2,3),true) ((3,2),true) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u2149581322 a167936032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a134381600 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134381600 a671252512 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671252512) ((2,3),true) ((3,3),true) (good_php_transport p5_30214 p4_2103 RUPResearch.KernelBase.u2149581322 a671252512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a2281865248 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281865248) ((2,3),true) ((3,2),true) (good_php_transport p5_31204 p4_3102 RUPResearch.KernelBase.u2149581322 a2281865248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a8724316192 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724316192) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0123 RUPResearch.KernelBase.u550293209602 a8724316192 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a34494119968 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34494119968) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_1023 RUPResearch.KernelBase.u550293209602 a34494119968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a137573335072 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335072) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_2013 RUPResearch.KernelBase.u550293209602 a137573335072 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a134381600 a549890195488 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890195488) ((2,3),true) ((3,2),true) (good_php_transport p5_14230 p4_3012 RUPResearch.KernelBase.u550293209602 a549890195488 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a41951240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false)}

def a41951242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false),((3,0),false)}

def a41951272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,3),false),((3,0),false)}

def a41951368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,3),false),((3,0),false)}

def a41951752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,3),false),((3,0),false)}

def a41953288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,3),false),((3,0),false)}

def a41984008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,3),false),((3,0),false)}

def a42082312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false),((3,0),false)}

def a42475528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,3),false),((3,0),false)}

def a44048392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false)}

def a176168968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((3,1),false)}

def a578822152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((3,2),false)}

def a2189434888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((3,3),false)}

def a34401689608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,1),false)}

theorem r168 : RobS (insert first (PHP 5 4)) 1 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a41951240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41951240 a41951242 (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41951240 a41951242 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951242) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2149581322 a41951242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951272 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951272) ((3,2),true) ((3,3),true) (good_php_transport p5_01324 p4_2103 RUPResearch.KernelBase.u2149581322 a41951272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951368 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951368) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_3102 RUPResearch.KernelBase.u2149581322 a41951368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951752 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41951752) ((3,2),true) ((3,3),true) (good_php_transport p5_13024 p4_0213 RUPResearch.KernelBase.u2149581322 a41951752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41953288 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41953288) ((3,2),true) ((3,3),true) (good_php_transport p5_10324 p4_1203 RUPResearch.KernelBase.u2149581322 a41953288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41984008 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a41984008) ((3,2),true) ((3,3),true) (good_php_transport p5_12304 p4_3201 RUPResearch.KernelBase.u2149581322 a41984008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42082312 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42082312) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u2149581322 a42082312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a42475528 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42475528) ((3,2),true) ((3,3),true) (good_php_transport p5_20314 p4_1302 RUPResearch.KernelBase.u2149581322 a42475528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a44048392 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44048392) ((3,2),true) ((3,3),true) (good_php_transport p5_21304 p4_2301 RUPResearch.KernelBase.u2149581322 a44048392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a41951240 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a41951240 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41951240 a176168968 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176168968) ((3,2),true) ((3,3),true) (good_php_transport p5_30124 p4_1023 RUPResearch.KernelBase.u2149581322 a176168968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a578822152 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578822152) ((3,3),true) ((4,1),true) (good_php_transport p5_31024 p4_2013 RUPResearch.KernelBase.u2149581322 a578822152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a2189434888 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189434888) ((3,2),true) ((4,1),true) (good_php_transport p5_32014 p4_3012 RUPResearch.KernelBase.u2149581322 a2189434888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a8631885832 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8631885832) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u550293209602 a8631885832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a34401689608 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401689608) ((3,2),true) ((3,3),true) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u550293209602 a34401689608 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a137480904712 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480904712) ((3,2),true) ((3,3),true) (good_php_transport p5_14302 p4_2013 RUPResearch.KernelBase.u550293209602 a137480904712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a41951240 a549797765128 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549797765128) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u550293209602 a549797765128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a537034760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a537034762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a537034792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false),((3,2),false)}

def a537034888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((3,2),false)}

def a537035272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,0),false),((3,2),false)}

def a537036808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((3,2),false)}

def a537042952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((3,2),false)}

def a537559048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,1),false),((3,2),false)}

def a539131912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((3,2),false)}

def a545423368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,3),false),((3,2),false)}

def a570589192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false)}

def a671252488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,1),false),((3,2),false)}

def a2684518408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((3,3),false)}

def a34896773128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,1),false)}

theorem r169 : RobS (insert first (PHP 5 4)) 1 (↑a537034760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a537034760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537034760 a537034762 (by decide +kernel) (good_php_insert_witness (C := first) (U := a537034762) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u2149581322 a537034762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537034760 a537034762 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537034762) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u2149581322 a537034762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537034760 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537034760 a537034792 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537034792) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_2103 RUPResearch.KernelBase.u2149581322 a537034792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537034888 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537034888) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_3102 RUPResearch.KernelBase.u2149581322 a537034888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537035272 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537035272) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_0312 RUPResearch.KernelBase.u2149581322 a537035272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537036808 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537036808) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_1302 RUPResearch.KernelBase.u2149581322 a537036808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537042952 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537042952) ((2,3),true) ((3,3),true) (good_php_transport p5_13204 p4_2301 RUPResearch.KernelBase.u2149581322 a537042952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537034760 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537034760 a537034760 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537034760 a537559048 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537559048) ((2,3),true) ((3,3),true) (good_php_transport p5_20314 p4_1023 RUPResearch.KernelBase.u2149581322 a537559048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a539131912 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539131912) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u2149581322 a539131912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a545423368 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545423368) ((3,3),true) ((4,1),true) (good_php_transport p5_21034 p4_3012 RUPResearch.KernelBase.u2149581322 a545423368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a570589192 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570589192) ((2,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0213 RUPResearch.KernelBase.u2149581322 a570589192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a671252488 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671252488) ((2,3),true) ((3,3),true) (good_php_transport p5_30214 p4_1203 RUPResearch.KernelBase.u2149581322 a671252488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a537034760 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537034760 a2684518408 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684518408) ((2,3),true) ((4,1),true) (good_php_transport p5_31204 p4_3201 RUPResearch.KernelBase.u2149581322 a2684518408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a9126969352 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126969352) ((2,3),true) ((3,3),true) (good_php_transport p5_24031 p4_0123 RUPResearch.KernelBase.u550293209602 a9126969352 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a34896773128 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896773128) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_1023 RUPResearch.KernelBase.u550293209602 a34896773128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a137975988232 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137975988232) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u550293209602 a137975988232 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537034760 a550292848648 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292848648) ((2,3),true) ((3,3),true) (good_php_transport p5_14203 p4_3012 RUPResearch.KernelBase.u550293209602 a550292848648 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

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

def a36507361288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,1),false)}

theorem r170 : RobS (insert first (PHP 5 4)) 1 (↑a2147622920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2147622920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147622920 a2147622922 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622922) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2149581322 a2147622922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147622920 a2147622922 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622922) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2149581322 a2147622922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2147622952 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147622952) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2103 RUPResearch.KernelBase.u2149581322 a2147622952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147623048 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147623048) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_3102 RUPResearch.KernelBase.u2149581322 a2147623048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147623432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147623432) ((2,3),true) ((3,2),true) (good_php_transport p5_12034 p4_0213 RUPResearch.KernelBase.u2149581322 a2147623432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147624968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147624968) ((2,3),true) ((3,2),true) (good_php_transport p5_10234 p4_1203 RUPResearch.KernelBase.u2149581322 a2147624968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2147655688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2147655688) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_3201 RUPResearch.KernelBase.u2149581322 a2147655688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a2148147208 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2148147208) ((2,3),true) ((3,2),true) (good_php_transport p5_20134 p4_1023 RUPResearch.KernelBase.u2149581322 a2148147208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2149720072 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149720072) ((2,3),true) ((3,2),true) (good_php_transport p5_21034 p4_2013 RUPResearch.KernelBase.u2149581322 a2149720072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2156011528 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156011528) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u2149581322 a2156011528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2181177352 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181177352) ((2,3),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u2149581322 a2181177352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2281840648 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281840648) ((2,3),true) ((3,2),true) (good_php_transport p5_30214 p4_1302 RUPResearch.KernelBase.u2149581322 a2281840648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2684493832 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684493832) ((2,3),true) ((4,1),true) (good_php_transport p5_31204 p4_2301 RUPResearch.KernelBase.u2149581322 a2684493832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a2147622920 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147622920 a10737557512 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737557512) ((2,3),true) ((3,2),true) (good_php_transport p5_24013 p4_0123 RUPResearch.KernelBase.u550293209602 a10737557512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a36507361288 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507361288) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1023 RUPResearch.KernelBase.u550293209602 a36507361288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a139586576392 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586576392) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_2013 RUPResearch.KernelBase.u550293209602 a139586576392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2147622920 a551903436808 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551903436808) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u550293209602 a551903436808 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a136347650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false)}

def a136347658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false),((3,1),false)}

def a136347682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,2),false),((3,1),false)}

def a136347778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,2),false),((3,1),false)}

def a136348162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,2),false),((3,1),false)}

def a136349698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false),((3,1),false)}

def a136355842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,2),false),((3,1),false)}

def a136478722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,2),false),((3,1),false)}

def a136871938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false),((3,1),false)}

def a144736258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((2,3),false),((3,1),false)}

def a169902082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,0),false),((3,1),false)}

def a673218562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false),((3,2),false)}

def a2283831298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false),((3,3),false)}

def a8726282242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

theorem r171 : RobS (insert first (PHP 5 4)) 1 (↑a136347650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a136347650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136347650 a136347658 (by decide +kernel) (good_php_insert_witness (C := first) (U := a136347658) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1023 RUPResearch.KernelBase.u2149581322 a136347658 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136347650 a136347650 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136347650 a136347658 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136347658) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1023 RUPResearch.KernelBase.u2149581322 a136347658 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136347682 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136347682) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_2013 RUPResearch.KernelBase.u2149581322 a136347682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136347778 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136347778) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u2149581322 a136347778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136348162 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136348162) ((2,3),true) ((3,2),true) (good_php_transport p5_10324 p4_0312 RUPResearch.KernelBase.u2149581322 a136348162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136349698 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136349698) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_1302 RUPResearch.KernelBase.u2149581322 a136349698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136355842 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136355842) ((2,3),true) ((3,2),true) (good_php_transport p5_12034 p4_2301 RUPResearch.KernelBase.u2149581322 a136355842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136347650 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136347650 a136478722 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136478722) ((2,3),true) ((3,2),true) (good_php_transport p5_20314 p4_0213 RUPResearch.KernelBase.u2149581322 a136478722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136871938 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136871938) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u2149581322 a136871938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136347650 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136347650 a144736258 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a144736258) ((3,2),true) ((3,3),true) (good_php_transport p5_21034 p4_3201 RUPResearch.KernelBase.u2149581322 a144736258 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a169902082 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a169902082) ((2,3),true) ((3,2),true) (good_php_transport p5_30214 p4_0123 RUPResearch.KernelBase.u2149581322 a169902082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a136347650 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136347650 a673218562 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673218562) ((2,3),true) ((3,3),true) (good_php_transport p5_32014 p4_2103 RUPResearch.KernelBase.u2149581322 a673218562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a2283831298 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2283831298) ((2,3),true) ((3,2),true) (good_php_transport p5_31024 p4_3102 RUPResearch.KernelBase.u2149581322 a2283831298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a8726282242 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726282242) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_0123 RUPResearch.KernelBase.u550293209602 a8726282242 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a34496086018 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34496086018) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_1023 RUPResearch.KernelBase.u550293209602 a34496086018 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a137575301122 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137575301122) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u550293209602 a137575301122 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a136347650 a549892161538 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892161538) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_3012 RUPResearch.KernelBase.u550293209602 a549892161538 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a537427970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false)}

def a537427978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,1),false),((3,2),false)}

def a537428002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false),((3,2),false)}

def a537428098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false),((3,2),false)}

def a537428482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,1),false),((3,2),false)}

def a537430018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,1),false),((3,2),false)}

def a537436162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false),((3,2),false)}

def a537559042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,1),false),((3,2),false)}

def a539525122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false),((3,2),false)}

def a545816578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,3),false),((3,2),false)}

def a570982402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,0),false),((3,2),false)}

def a671645698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,1),false),((3,2),false)}

def a2684911618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false),((3,3),false)}

def a9127362562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

theorem r172 : RobS (insert first (PHP 5 4)) 1 (↑a537427970 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a537427970 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537427970 a537427978 (by decide +kernel) (good_php_insert_witness (C := first) (U := a537427978) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u2149581322 a537427978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537427970 a537427970 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537427970 a537427978 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537427978) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u2149581322 a537427978 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a537428002 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537428002) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_2013 RUPResearch.KernelBase.u2149581322 a537428002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a537428098 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537428098) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u2149581322 a537428098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a537428482 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537428482) ((2,3),true) ((3,3),true) (good_php_transport p5_10234 p4_0312 RUPResearch.KernelBase.u2149581322 a537428482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a537430018 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537430018) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_1302 RUPResearch.KernelBase.u2149581322 a537430018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a537436162 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537436162) ((2,3),true) ((3,3),true) (good_php_transport p5_13024 p4_2301 RUPResearch.KernelBase.u2149581322 a537436162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a537427970 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537427970 a537559042 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537559042) ((2,3),true) ((3,3),true) (good_php_transport p5_20314 p4_0123 RUPResearch.KernelBase.u2149581322 a537559042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a537427970 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537427970 a539525122 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539525122) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2103 RUPResearch.KernelBase.u2149581322 a539525122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a545816578 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545816578) ((3,3),true) ((4,1),true) (good_php_transport p5_21034 p4_3102 RUPResearch.KernelBase.u2149581322 a545816578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a570982402 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570982402) ((2,3),true) ((3,3),true) (good_php_transport p5_30214 p4_0213 RUPResearch.KernelBase.u2149581322 a570982402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a671645698 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671645698) ((2,3),true) ((3,3),true) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u2149581322 a671645698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a537427970 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537427970 a2684911618 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684911618) ((2,3),true) ((4,1),true) (good_php_transport p5_31024 p4_3201 RUPResearch.KernelBase.u2149581322 a2684911618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a9127362562 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127362562) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u550293209602 a9127362562 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a34897166338 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34897166338) ((2,3),true) ((3,3),true) (good_php_transport p5_24031 p4_1023 RUPResearch.KernelBase.u550293209602 a34897166338 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a137976381442 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137976381442) ((2,3),true) ((3,3),true) (good_php_transport p5_34021 p4_2013 RUPResearch.KernelBase.u550293209602 a137976381442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a537427970 a550293241858 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293241858) ((2,3),true) ((3,3),true) (good_php_transport p5_14023 p4_3012 RUPResearch.KernelBase.u550293209602 a550293241858 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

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

def a137984215042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,2),false)}

def a146037278722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false),((4,2),false)}

def a171807082498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false),((4,2),false)}

def a687203158018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false),((4,3),false)}

theorem r173 : RobS (insert first (PHP 5 4)) 1 (↑a137447344130 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a137447344130 a137984215042 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137984215042) ((3,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u550293209602 a137984215042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a139594827778 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594827778) ((3,2),true) ((4,1),true) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u550293209602 a139594827778 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a146037278722 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146037278722) ((3,2),true) ((3,3),true) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u2149581322 a146037278722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a171807082498 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171807082498) ((3,2),true) ((3,3),true) (good_php_transport p5_41023 p4_1203 RUPResearch.KernelBase.u2149581322 a171807082498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a687203158018 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687203158018) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_3201 RUPResearch.KernelBase.u2149581322 a687203158018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a142614530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false)}

def a142614538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false),((3,1),false)}

def a142614562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,3),false),((3,1),false)}

def a142614658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,3),false),((3,1),false)}

def a142615042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,3),false),((3,1),false)}

def a142616578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false),((3,1),false)}

def a142647298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,3),false),((3,1),false)}

def a142745602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,3),false),((3,1),false)}

def a143138818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,3),false),((3,1),false)}

def a144711682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((2,3),false),((3,1),false)}

def a176168962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,0),false),((3,1),false)}

def a679485442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false),((3,2),false)}

def a2290098178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false),((3,3),false)}

def a8732549122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false),((4,0),false)}

theorem r174 : RobS (insert first (PHP 5 4)) 1 (↑a142614530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a142614530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142614530 a142614538 (by decide +kernel) (good_php_insert_witness (C := first) (U := a142614538) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_1023 RUPResearch.KernelBase.u2149581322 a142614538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142614530 a142614530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142614530 a142614538 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142614538) ((3,2),true) ((3,3),true) (good_php_transport p5_03124 p4_1023 RUPResearch.KernelBase.u2149581322 a142614538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a142614562 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142614562) ((3,2),true) ((3,3),true) (good_php_transport p5_01324 p4_2013 RUPResearch.KernelBase.u2149581322 a142614562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a142614658 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142614658) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_3012 RUPResearch.KernelBase.u2149581322 a142614658 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a142615042 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142615042) ((3,2),true) ((3,3),true) (good_php_transport p5_10324 p4_0213 RUPResearch.KernelBase.u2149581322 a142615042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a142616578 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142616578) ((3,2),true) ((3,3),true) (good_php_transport p5_13024 p4_1203 RUPResearch.KernelBase.u2149581322 a142616578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a142614530 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142614530 a142647298 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142647298) ((3,2),true) ((3,3),true) (good_php_transport p5_12034 p4_3201 RUPResearch.KernelBase.u2149581322 a142647298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a142745602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142745602) ((3,2),true) ((3,3),true) (good_php_transport p5_20314 p4_0312 RUPResearch.KernelBase.u2149581322 a142745602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a143138818 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a143138818) ((3,2),true) ((3,3),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u2149581322 a143138818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a144711682 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a144711682) ((3,2),true) ((3,3),true) (good_php_transport p5_21034 p4_2301 RUPResearch.KernelBase.u2149581322 a144711682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a142614530 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142614530 a176168962 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176168962) ((3,2),true) ((3,3),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u2149581322 a176168962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a142614530 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142614530 a679485442 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a679485442) ((3,3),true) ((4,1),true) (good_php_transport p5_31024 p4_2103 RUPResearch.KernelBase.u2149581322 a679485442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a2290098178 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290098178) ((3,2),true) ((4,1),true) (good_php_transport p5_32014 p4_3102 RUPResearch.KernelBase.u2149581322 a2290098178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a8732549122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732549122) ((3,2),true) ((3,3),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u550293209602 a8732549122 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a34502352898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34502352898) ((3,2),true) ((3,3),true) (good_php_transport p5_34012 p4_1023 RUPResearch.KernelBase.u550293209602 a34502352898 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a137581568002 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581568002) ((3,2),true) ((3,3),true) (good_php_transport p5_14032 p4_2013 RUPResearch.KernelBase.u550293209602 a137581568002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a142614530 a549898428418 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549898428418) ((3,2),true) ((3,3),true) (good_php_transport p5_24031 p4_3012 RUPResearch.KernelBase.u550293209602 a549898428418 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

def a545261570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false)}

def a545261578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false),((3,2),false)}

def a545261602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false),((3,2),false)}

def a545261698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false),((3,2),false)}

def a545262082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false),((3,2),false)}

def a545269762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false),((3,2),false)}

def a545294338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false),((3,2),false)}

def a545392642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false),((3,2),false)}

def a545785858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false),((3,2),false)}

def a547358722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((3,2),false)}

def a578816002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false),((3,2),false)}

def a679479298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a2692745218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((3,3),false)}

def a9135196162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,0),false)}

theorem r175 : RobS (insert first (PHP 5 4)) 1 (↑a545261570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a545261570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545261570 a545261578 (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261578) ((3,3),true) ((4,1),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u2149581322 a545261578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545261570 a545261570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a545261578 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261578) ((3,3),true) ((4,1),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u2149581322 a545261578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261602 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261602) ((3,3),true) ((4,1),true) (good_php_transport p5_03124 p4_2013 RUPResearch.KernelBase.u2149581322 a545261602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261698 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545261698) ((3,3),true) ((4,1),true) (good_php_transport p5_02134 p4_3012 RUPResearch.KernelBase.u2149581322 a545261698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545262082 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545262082) ((3,3),true) ((4,1),true) (good_php_transport p5_10324 p4_0123 RUPResearch.KernelBase.u2149581322 a545262082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a545269762 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545269762) ((3,3),true) ((4,1),true) (good_php_transport p5_13024 p4_2103 RUPResearch.KernelBase.u2149581322 a545269762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545294338 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545294338) ((3,3),true) ((4,1),true) (good_php_transport p5_12034 p4_3102 RUPResearch.KernelBase.u2149581322 a545294338 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545392642 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545392642) ((3,3),true) ((4,1),true) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u2149581322 a545392642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545785858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545785858) ((3,3),true) ((4,1),true) (good_php_transport p5_21034 p4_1302 RUPResearch.KernelBase.u2149581322 a545785858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a547358722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a547358722) ((3,3),true) ((4,1),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u2149581322 a547358722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a578816002 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578816002) ((3,3),true) ((4,1),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u2149581322 a578816002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a679479298 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a679479298) ((3,3),true) ((4,1),true) (good_php_transport p5_31024 p4_1203 RUPResearch.KernelBase.u2149581322 a679479298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a545261570 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545261570 a2692745218 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2692745218) ((4,1),true) ((4,2),true) (good_php_transport p5_32014 p4_3201 RUPResearch.KernelBase.u2149581322 a2692745218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a9135196162 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135196162) ((3,3),true) ((4,1),true) (good_php_transport p5_04132 p4_0123 RUPResearch.KernelBase.u550293209602 a9135196162 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a34904999938 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904999938) ((3,3),true) ((4,2),true) (good_php_transport p5_14032 p4_1023 RUPResearch.KernelBase.u550293209602 a34904999938 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a137984215042 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137984215042) ((3,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u550293209602 a137984215042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a545261570 a550301075458 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301075458) ((3,3),true) ((4,1),true) (good_php_transport p5_24013 p4_3012 RUPResearch.KernelBase.u550293209602 a550301075458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))

#print axioms r175

end RUPResearch.KernelDominance6
