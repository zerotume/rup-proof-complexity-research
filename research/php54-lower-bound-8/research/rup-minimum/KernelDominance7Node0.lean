import KernelDominance7Data

namespace RUPResearch.KernelDominance7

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

def a728635148810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r0 : RobS (insert first (PHP 5 4)) 1 (↑a689879121920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a689879121920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a689879121920 a689879121922 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879121922) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u2099722 a689879121922 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a689879121920 a689879121922 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879121922) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u2099722 a689879121922 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879121928 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879121928) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_2310 RUPResearch.KernelBase.u2099722 a689879121928 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879121952 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879121952) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u133642 a689879121952 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879122048 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879122048) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_3201 RUPResearch.KernelBase.u133642 a689879122048 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879122432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879122432) ((2,3),true) ((4,1),false) (good_php_transport p5_34102 p4_2301 RUPResearch.KernelBase.u2099722 a689879122432 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879123968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879123968) ((2,3),true) ((4,1),false) (good_php_transport p5_34102 p4_2310 RUPResearch.KernelBase.u2099722 a689879123968 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879130112 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879130112) ((2,3),true) ((4,1),false) (good_php_transport p5_34102 p4_2301 RUPResearch.KernelBase.u133642 a689879130112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879154688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879154688) ((2,3),true) ((4,1),false) (good_php_transport p5_34102 p4_3201 RUPResearch.KernelBase.u133642 a689879154688 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879252992 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879252992) ((2,3),true) ((4,1),false) (good_php_transport p5_34201 p4_2301 RUPResearch.KernelBase.u2099722 a689879252992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879646208 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689879646208) ((2,3),true) ((4,1),false) (good_php_transport p5_34201 p4_2310 RUPResearch.KernelBase.u2099722 a689879646208 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689881219072 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689881219072) ((2,3),true) ((4,1),false) (good_php_transport p5_34201 p4_2301 RUPResearch.KernelBase.u133642 a689881219072 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inr (branch_weaken a689879121920 a689883349120 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689883349120) ((2,3),true) ((2,3),true) good689883349120 (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a728635148810 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728635148810) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u689889647210 a728635148810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a689879121920 a728635148810 ((3,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728635148810) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u689889647210 a728635148810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879121920 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689879121920 a689879121920 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a689879121920 a728635148810 ((4,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728635148810) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u689889647210 a728635148810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a728635148810 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728635148810) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u689889647210 a728635148810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689879121920 a689879121920 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689879121920 a689879121920 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r1 : RobS (insert first (PHP 5 4)) 1 (↑a560526786560 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a560526786560 a560535175168 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535175168) ((3,2),true) ((4,1),false) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u133642 a560535175168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560526786560 a715550894120 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715550894120) ((3,2),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u689889647210 a715550894120 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a664212613160 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a560526786560 a664212613160 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a715550894120 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715550894120) ((3,2),true) ((3,2),true) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u689889647210 a715550894120 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a560526786560 a560526786560 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r2 : RobS (insert first (PHP 5 4)) 1 (↑a146599313408 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a146599313408 a146607702016 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146607702016) ((3,3),true) ((4,1),false) (good_php_transport p5_34201 p4_0231 RUPResearch.KernelBase.u2099722 a146607702016 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313408 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146599313408 a714751903880 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a714751903880) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u689889647210 a714751903880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313408 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146599313408 a458060499080 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458060499080) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u689889647210 a458060499080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313408 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146599313408 a458060499080 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458060499080) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u689889647210 a458060499080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146599313408 a146599313408 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146599313408 a714751903880 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a714751903880) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u689889647210 a714751903880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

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

def a552046428160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

theorem r3 : RobS (insert first (PHP 5 4)) 1 (↑a2290614272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2290614272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2290614272 a2290614274 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614274) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u2099722 a2290614274 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2290614272 a2290614274 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614274) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u2099722 a2290614274 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614280 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614280) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u133642 a2290614280 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614304 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614304) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_1320 RUPResearch.KernelBase.u2099722 a2290614304 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614400 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614400) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_3102 RUPResearch.KernelBase.u133642 a2290614400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614784 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290614784) ((3,2),true) ((4,1),false) (good_php_transport p5_23104 p4_1302 RUPResearch.KernelBase.u2099722 a2290614784 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290616320 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290616320) ((3,2),true) ((4,1),false) (good_php_transport p5_23104 p4_1302 RUPResearch.KernelBase.u133642 a2290616320 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290622464 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290622464) ((3,2),true) ((4,1),false) (good_php_transport p5_23104 p4_1320 RUPResearch.KernelBase.u2099722 a2290622464 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290647040 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290647040) ((3,2),true) ((4,1),false) (good_php_transport p5_23104 p4_3102 RUPResearch.KernelBase.u133642 a2290647040 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inr (branch_weaken a2290614272 a148623663650 ((2,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a148623663650 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a148623663650 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a2290614272 a148623663650 ((3,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148623663650) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u689889647210 a148623663650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a2290614272 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2290614272 a10880548864 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10880548864) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u2099722 a10880548864 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a36650352640 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36650352640) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u133642 a36650352640 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a139729567744 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139729567744) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_1320 RUPResearch.KernelBase.u2099722 a139729567744 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2290614272 a552046428160 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046428160) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_3102 RUPResearch.KernelBase.u133642 a552046428160 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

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

theorem r4 : RobS (insert first (PHP 5 4)) 1 (↑a673710080 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a673710080 a673710080 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673710080 a673710080 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673710080 a560135242370 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560135242370) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u689889647210 a560135242370 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a560135242370 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560135242370) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u689889647210 a560135242370 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a673710080 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673710080 a673710080 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673710080 a561188078210 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561188078210) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_1203 RUPResearch.KernelBase.u689889647210 a561188078210 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a9263644672 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9263644672) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_1203 RUPResearch.KernelBase.u2099722 a9263644672 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a35033448448 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35033448448) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1203 RUPResearch.KernelBase.u133642 a35033448448 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a138112663552 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138112663552) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2103 RUPResearch.KernelBase.u133642 a138112663552 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a673710080 a550429523968 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550429523968) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u2099722 a550429523968 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r5 : RobS (insert first (PHP 5 4)) 1 (↑a168427520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a168427520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a168427520 a168427522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427522) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u133642 a168427522 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a168427520 a168427522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427522) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u133642 a168427522 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427528 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427528) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u133642 a168427528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427552) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u2099722 a168427552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427648) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0132 RUPResearch.KernelBase.u2099722 a168427648 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168428032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168428032) ((2,3),true) ((3,2),true) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u133642 a168428032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168429568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168429568) ((2,3),true) ((3,2),true) (good_php_transport p5_23104 p4_1023 RUPResearch.KernelBase.u133642 a168429568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168435712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168435712) ((2,3),true) ((3,2),true) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u2099722 a168435712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168460288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168460288) ((2,3),true) ((3,2),true) (good_php_transport p5_23104 p4_0132 RUPResearch.KernelBase.u2099722 a168460288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427520 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a168427520 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a689785446560 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785446560) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u689889647210 a689785446560 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a688983285920 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a168427520 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a688983285920 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a689785446560 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785446560) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u689889647210 a689785446560 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a8758362112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362112) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u133642 a8758362112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a34528165888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34528165888) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u133642 a34528165888 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a137607380992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137607380992) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u2099722 a137607380992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a549924241408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549924241408) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u2099722 a549924241408 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r6 : RobS (insert first (PHP 5 4)) 1 (↑a2189557760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2189557760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2189557760 a2189557762 (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557762) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u133642 a2189557762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2189557760 a2189557762 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557762) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u133642 a2189557762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557768 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557768) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u2099722 a2189557768 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557792 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557792) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_0321 RUPResearch.KernelBase.u2099722 a2189557792 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557888 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189557888) ((3,2),true) ((4,1),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u133642 a2189557888 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189558272 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189558272) ((3,2),true) ((4,1),false) (good_php_transport p5_23104 p4_0312 RUPResearch.KernelBase.u133642 a2189558272 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189559808 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189559808) ((3,2),true) ((4,1),false) (good_php_transport p5_23104 p4_0312 RUPResearch.KernelBase.u2099722 a2189559808 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189565952 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189565952) ((3,2),true) ((4,1),false) (good_php_transport p5_23104 p4_0321 RUPResearch.KernelBase.u2099722 a2189565952 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189590528 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189590528) ((3,2),true) ((4,1),false) (good_php_transport p5_23104 p4_3012 RUPResearch.KernelBase.u133642 a2189590528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a174593812520 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174593812520) ((4,1),false) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u689889647210 a174593812520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a174393272360 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a174393272360 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((3,2),true) ((3,2),true) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a174593812520 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174593812520) ((4,1),false) ((4,1),false) (good_php_transport p5_23014 p4_0312 RUPResearch.KernelBase.u689889647210 a174593812520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a2189557760 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2189557760 a10779492352 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10779492352) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u133642 a10779492352 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a36549296128 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36549296128) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u2099722 a36549296128 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a139628511232 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139628511232) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_0321 RUPResearch.KernelBase.u2099722 a139628511232 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2189557760 a551945371648 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945371648) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_3012 RUPResearch.KernelBase.u133642 a551945371648 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a572653568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572653570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572653576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572653600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572653696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572654080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572655616 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572661760 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572686336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a9162588160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a34932391936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false)}

def a138011607040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a550328467456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a585904851080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

def a586907551880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r7 : RobS (insert first (PHP 5 4)) 1 (↑a572653568 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a572653568 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a572653568 a572653570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653570) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u133642 a572653570 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a572653568 a572653570 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653570) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u133642 a572653570 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653576 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653576) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u2099722 a572653576 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653600 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653600) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u133642 a572653600 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653696 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653696) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_0231 RUPResearch.KernelBase.u2099722 a572653696 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572654080 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572654080) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_0213 RUPResearch.KernelBase.u133642 a572654080 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572655616 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572655616) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_0213 RUPResearch.KernelBase.u2099722 a572655616 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572661760 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572661760) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_2013 RUPResearch.KernelBase.u133642 a572661760 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572686336 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572686336) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_0231 RUPResearch.KernelBase.u2099722 a572686336 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653568 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572653568 a586907551880 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586907551880) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u689889647210 a586907551880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653568 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572653568 a585904851080 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585904851080) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0213 RUPResearch.KernelBase.u689889647210 a585904851080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653568 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572653568 a585904851080 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585904851080) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0213 RUPResearch.KernelBase.u689889647210 a585904851080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653568 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572653568 a586907551880 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586907551880) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u689889647210 a586907551880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a9162588160 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9162588160) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_0213 RUPResearch.KernelBase.u133642 a9162588160 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a34932391936 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34932391936) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_0213 RUPResearch.KernelBase.u2099722 a34932391936 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a138011607040 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011607040) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2013 RUPResearch.KernelBase.u133642 a138011607040 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a550328467456 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550328467456) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_0231 RUPResearch.KernelBase.u2099722 a550328467456 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a37054578688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37054578690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37054578696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37054578720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37054578816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37054579200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37054580736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37054586880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37054611456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a45644513280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45745768970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45795904010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a174493532160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a586810392576 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r8 : RobS (insert first (PHP 5 4)) 1 (↑a37054578688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a37054578688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a37054578688 a37054578690 (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054578690) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0123 u37054579200 a37054578690 (by decide +kernel) good37054579200) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a37054578688 a37054578690 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054578690) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0123 u37054579200 a37054578690 (by decide +kernel) good37054579200) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054578696 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054578696) ((4,1),false) ((4,1),false) good37054578696 (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054578720 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054578720) ((4,1),false) ((4,1),false) good37054578720 (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054578816 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054578816) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0132 u37054578720 a37054578816 (by decide +kernel) good37054578720) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054579200 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054579200) ((4,1),false) ((4,1),false) good37054579200 (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054580736 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054580736) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0123 u37054578696 a37054580736 (by decide +kernel) good37054578696) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054586880 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054586880) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0123 u37054578720 a37054586880 (by decide +kernel) good37054578720) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054611456 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37054611456) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0132 u37054578720 a37054611456 (by decide +kernel) good37054578720) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a45795904010 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,1),false) ((4,1),false) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a45745768970 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,1),false) ((4,1),false) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054578688 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37054578688 a37054578688 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37054578688 a45745768970 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,1),false) ((4,1),false) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a45795904010 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,1),false) ((4,1),false) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054578688 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37054578688 a37054578688 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37054578688 a45644513280 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45644513280) ((4,1),false) ((4,1),false) good45644513280 (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a37054578688 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37054578688 a174493532160 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174493532160) ((4,1),false) ((4,1),false) good174493532160 (by decide +kernel)))
  · exact Or.inl (branch_weaken a37054578688 a586810392576 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586810392576) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_0132 u174493532160 a586810392576 (by decide +kernel) good174493532160) (by decide +kernel)))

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

theorem r9 : RobS (insert first (PHP 5 4)) 1 (↑a687205253120 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a687205253120 a726028126730 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726028126730) ((4,1),false) ((4,1),false) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u689889647210 a726028126730 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a713143421450 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205253120 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687205253120 a687205253120 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687205253120 a687238807552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687238807552) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u2099722 a687238807552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687339470848 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687339470848) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_2310 RUPResearch.KernelBase.u2099722 a687339470848 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687742124032 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687742124032) ((3,3),true) ((4,1),false) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u133642 a687742124032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a689352736768 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689352736768) ((3,2),true) ((4,1),false) (good_php_transport p5_24301 p4_3201 RUPResearch.KernelBase.u133642 a689352736768 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a713143421450 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713143421450) ((3,2),true) ((3,3),true) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u689889647210 a713143421450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a726028126730 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726028126730) ((4,1),false) ((4,1),false) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u689889647210 a726028126730 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687205253120 a687205253120 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687205253120 a687205253120 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r10 : RobS (insert first (PHP 5 4)) 1 (↑a558354268160 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a558354268160 a558354268160 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a558354268160 a662106941480 ((2,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662106941480) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u689889647210 a662106941480 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a662106941480 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662106941480) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u689889647210 a662106941480 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268160 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354268160 a558387822592 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558387822592) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_0312 RUPResearch.KernelBase.u133642 a558387822592 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558488485888 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558488485888) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_0312 RUPResearch.KernelBase.u2099722 a558488485888 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558891139072 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558891139072) ((3,3),true) ((4,1),false) (good_php_transport p5_24301 p4_0321 RUPResearch.KernelBase.u2099722 a558891139072 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a560501751808 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560501751808) ((3,2),true) ((4,1),false) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u133642 a560501751808 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268160 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558354268160 a662106941480 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662106941480) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u689889647210 a662106941480 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a558354268160 a662106941480 ((4,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662106941480) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u689889647210 a662106941480 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558354268160 a558354268160 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r11 : RobS (insert first (PHP 5 4)) 1 (↑a146031116288 : Set (Literal (Fin 5 × Fin 4))) := by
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
  · exact Or.inl (branch_weaken a146031116288 a146031116288 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146031116288 a715253254280 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715253254280) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u689889647210 a715253254280 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116288 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146031116288 a457559148680 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457559148680) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u689889647210 a457559148680 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146064670720 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146064670720) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0213 RUPResearch.KernelBase.u133642 a146064670720 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146165334016 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146165334016) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0213 RUPResearch.KernelBase.u2099722 a146165334016 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146567987200 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146567987200) ((2,3),true) ((3,3),true) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u133642 a146567987200 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a148178599936 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148178599936) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0231 RUPResearch.KernelBase.u2099722 a148178599936 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116288 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146031116288 a457559148680 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457559148680) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u689889647210 a457559148680 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146031116288 a146031116288 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146031116288 a715253254280 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715253254280) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_0213 RUPResearch.KernelBase.u689889647210 a715253254280 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a687194767520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,2),false),((4,3),false)}

def a687194768032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((4,2),false),((4,3),false)}

def a687194769568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((4,2),false),((4,3),false)}

def a687194775712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((4,2),false),((4,3),false)}

def a687194800288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((4,2),false),((4,3),false)}

def a687194898592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((4,2),false),((4,3),false)}

def a687195291808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((4,2),false),((4,3),false)}

def a687196864672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((4,2),false),((4,3),false)}

def a687203156128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((4,2),false),((4,3),false)}

def a687228321952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((4,2),false),((4,3),false)}

def a687328985248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((4,2),false),((4,3),false)}

def a687731638432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a689342251168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a713133001385 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a726017903270 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r12 : RobS (insert first (PHP 5 4)) 1 (↑a687194767520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a687194767520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687194767520 a726017903270 (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687194767520 a726017903270 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a713133001385 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194767520 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767520 a687194767520 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767520 a687194768032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194768032) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u2099722 a687194768032 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194769568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194769568) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2310 RUPResearch.KernelBase.u2099722 a687194769568 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194775712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194775712) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u133642 a687194775712 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194800288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194800288) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_3201 RUPResearch.KernelBase.u133642 a687194800288 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194898592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194898592) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2301 RUPResearch.KernelBase.u2099722 a687194898592 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687195291808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687195291808) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2310 RUPResearch.KernelBase.u2099722 a687195291808 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687196864672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687196864672) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2301 RUPResearch.KernelBase.u133642 a687196864672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687203156128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687203156128) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_3201 RUPResearch.KernelBase.u133642 a687203156128 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687228321952 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228321952) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2301 RUPResearch.KernelBase.u2099722 a687228321952 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687328985248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687328985248) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2310 RUPResearch.KernelBase.u2099722 a687328985248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687731638432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687731638432) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_2301 RUPResearch.KernelBase.u133642 a687731638432 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a689342251168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342251168) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3201 RUPResearch.KernelBase.u133642 a689342251168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a713133001385 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((2,3),true) ((3,2),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a726017903270 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((4,1),false) ((4,1),false) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194767520 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767520 a687194767520 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a558345748610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345749122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,0),false),((4,3),false)}

def a558345879682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,0),false),((4,3),false)}

def a558346272898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,0),false),((4,3),false)}

def a558354137218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558379303042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558479966338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,0),false),((4,3),false)}

def a560493232258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a662098684070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713638291610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r13 : RobS (insert first (PHP 5 4)) 1 (↑a558345748610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a558345748610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748610 a713638291610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a713638291610 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a662098684070 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662098684070) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u689889647210 a662098684070 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a558345749122 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345749122) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u133642 a558345749122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345750658 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345750658) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u2099722 a558345750658 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345756802 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345756802) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0321 RUPResearch.KernelBase.u2099722 a558345756802 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345781378 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345781378) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_3012 RUPResearch.KernelBase.u133642 a558345781378 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345879682 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345879682) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u133642 a558345879682 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558346272898 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558346272898) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u2099722 a558346272898 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558347845762 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347845762) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0321 RUPResearch.KernelBase.u2099722 a558347845762 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558354137218 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354137218) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_3012 RUPResearch.KernelBase.u133642 a558354137218 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558379303042 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379303042) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u133642 a558379303042 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558479966338 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558479966338) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u2099722 a558479966338 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558882619522 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882619522) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0321 RUPResearch.KernelBase.u2099722 a558882619522 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a560493232258 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560493232258) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3012 RUPResearch.KernelBase.u133642 a560493232258 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a662098684070 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662098684070) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u689889647210 a662098684070 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a713638291610 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146028888098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,2),false)}

def a146028888610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,0),false),((4,2),false)}

def a146028890146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,0),false),((4,2),false)}

def a146028896290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,0),false),((4,2),false)}

def a146028920866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((4,0),false),((4,2),false)}

def a146029019170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029412386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,0),false),((4,2),false)}

def a146030985250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,0),false),((4,2),false)}

def a146037276706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((4,0),false),((4,2),false)}

def a146062442530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146163105826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,0),false),((4,2),false)}

def a146565759010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a148176371746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a457557182630 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r14 : RobS (insert first (PHP 5 4)) 1 (↑a146028888098 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146028888098 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146028888098 a457557182630 (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146028888098 a146028888098 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a146028888098 a457557182630 ((0,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028888098 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888098 a457557182630 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028888610 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146028888610) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u133642 a146028888610 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028890146 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146028890146) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u2099722 a146028890146 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028896290 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146028896290) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2013 RUPResearch.KernelBase.u133642 a146028896290 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028920866 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146028920866) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0231 RUPResearch.KernelBase.u2099722 a146028920866 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146029019170 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029019170) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u133642 a146029019170 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146029412386 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029412386) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u2099722 a146029412386 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146030985250 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146030985250) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2013 RUPResearch.KernelBase.u133642 a146030985250 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146037276706 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146037276706) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_0231 RUPResearch.KernelBase.u2099722 a146037276706 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146062442530 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062442530) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u133642 a146062442530 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146163105826 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163105826) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u2099722 a146163105826 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146565759010 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146565759010) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_2013 RUPResearch.KernelBase.u133642 a146565759010 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a148176371746 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176371746) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0231 RUPResearch.KernelBase.u2099722 a148176371746 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028888098 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888098 a457557182630 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028888098 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a146028888098 a457557182630 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,1),false) ((4,1),false) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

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

theorem r15 : RobS (insert first (PHP 5 4)) 1 (↑a2281701512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2281701512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701512 a148866474650 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701512 a148866474650 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a148614816425 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a2281702024 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281702024) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u2099722 a2281702024 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281703560 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281703560) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u133642 a2281703560 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281709704 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281709704) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u2099722 a2281709704 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281734280 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281734280) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_3102 RUPResearch.KernelBase.u133642 a2281734280 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281832584 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281832584) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1302 RUPResearch.KernelBase.u2099722 a2281832584 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2282225800 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2282225800) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1302 RUPResearch.KernelBase.u133642 a2282225800 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2283798664 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2283798664) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1320 RUPResearch.KernelBase.u2099722 a2283798664 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2290090120 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290090120) ((3,2),true) ((4,1),false) (good_php_transport p5_03214 p4_3102 RUPResearch.KernelBase.u133642 a2290090120 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a148614816425 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a148866474650 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a10871636104 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10871636104) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u2099722 a10871636104 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a36641439880 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36641439880) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u133642 a36641439880 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a139720654984 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720654984) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u2099722 a139720654984 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a552037515400 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552037515400) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3102 RUPResearch.KernelBase.u133642 a552037515400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

#print axioms r15

end RUPResearch.KernelDominance7
