import KernelDominance6Node29

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a37145282568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145283080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145290760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37145315336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

theorem r480 : RobS (insert first (PHP 5 4)) 2 (↑a37145282568 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a37145282568 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a37145282568 a37145282570 (by decide +kernel) r148)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a37145282568 a37145282570 ((0,0),false) (by decide +kernel) (by decide +kernel) r148)
  · exact Or.inl (branch_weaken a37145282568 a37145282568 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282568 a37145282600 ((0,2),false) (by decide +kernel) (by decide +kernel) r145)
  · exact Or.inl (branch_weaken a37145282568 a37145282696 ((0,3),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a37145282568 a37145283080 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a37145282570 a37145283080 (by decide +kernel) (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a37145282568 a37145282568 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282568 a37145290760 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a37145282600 a37145290760 (by decide +kernel) (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a37145282568 a37145315336 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a37145282696 a37145315336 (by decide +kernel) (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a37145282568 a37145413640 ((2,0),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a37145282568 a37145282568 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282568 a37147379720 ((2,2),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a37145282568 a37153671176 ((2,3),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a37145282568 a37145282568 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a37145282568 a37145282568 ((3,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282568 a37145282568 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282568 a37145282568 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282568 a45735217160 ((4,0),false) (by decide +kernel) (by decide +kernel) r83)
  · exact Or.inl (branch_weaken a37145282568 a37145282568 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37145282568 a174584236040 ((4,2),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a37145282568 a586901096456 ((4,3),false) (by decide +kernel) (by decide +kernel) r78)

def a11425415682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425423874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r481 : RobS (insert first (PHP 5 4)) 2 (↑a11425415682 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a11425415682 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415682 a11425415690 (by decide +kernel) r153)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415690 ((0,1),false) (by decide +kernel) (by decide +kernel) r153)
  · exact Or.inl (branch_weaken a11425415682 a11425415714 ((0,2),false) (by decide +kernel) (by decide +kernel) r152)
  · exact Or.inl (branch_weaken a11425415682 a11425415810 ((0,3),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425417730 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a11425415690 a11425417730 (by decide +kernel) (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a11425415682 a11425423874 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a11425415714 a11425423874 (by decide +kernel) (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a11425415682 a11425448450 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a11425415810 a11425448450 (by decide +kernel) (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425939970 ((2,1),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a11425415682 a11427512834 ((2,2),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a11425415682 a11433804290 ((2,3),false) (by decide +kernel) (by decide +kernel) r91)
  · exact Or.inr (branch_weaken a11425415682 a11425415682 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a45785154050 ((4,1),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a11425415682 a148864369154 ((4,2),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a11425415682 a561181229570 ((4,3),false) (by decide +kernel) (by decide +kernel) r81)

def a137985925152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985925664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985927200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985957920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

theorem r482 : RobS (insert first (PHP 5 4)) 2 (↑a137985925152 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137985925152 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137985925152 a137985925154 (by decide +kernel) r162)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137985925152 a137985925154 ((0,0),false) (by decide +kernel) (by decide +kernel) r162)
  · exact Or.inl (branch_weaken a137985925152 a137985925160 ((0,1),false) (by decide +kernel) (by decide +kernel) r159)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a137985925280 ((0,3),false) (by decide +kernel) (by decide +kernel) r156)
  · exact Or.inl (branch_weaken a137985925152 a137985925664 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137985925154 a137985925664 (by decide +kernel) (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a137985925152 a137985927200 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137985925160 a137985927200 (by decide +kernel) (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a137985957920 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137985925280 a137985957920 (by decide +kernel) (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137985925152 a137985925152 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a138019479584 ((3,0),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a137985925152 a138120142880 ((3,1),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a140133408800 ((3,3),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a137985925152 a146575859744 ((4,0),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a137985925152 a172345663520 ((4,1),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a687741739040 ((4,3),false) (by decide +kernel) (by decide +kernel) r86)

def a34504837128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a34504837640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a34504845320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a34504869896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r483 : RobS (insert first (PHP 5 4)) 2 (↑a34504837128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34504837128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34504837128 a34504837130 (by decide +kernel) r183)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34504837128 a34504837130 ((0,0),false) (by decide +kernel) (by decide +kernel) r183)
  · exact Or.inl (branch_weaken a34504837128 a34504837128 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34504837128 a34504837160 ((0,2),false) (by decide +kernel) (by decide +kernel) r180)
  · exact Or.inl (branch_weaken a34504837128 a34504837256 ((0,3),false) (by decide +kernel) (by decide +kernel) r179)
  · exact Or.inl (branch_weaken a34504837128 a34504837640 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34504837130 a34504837640 (by decide +kernel) (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a34504837128 a34504837128 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34504837128 a34504845320 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34504837160 a34504845320 (by decide +kernel) (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a34504837128 a34504869896 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34504837256 a34504869896 (by decide +kernel) (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a34504837128 a34504837128 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a34504837128 a34504837128 ((2,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34504837128 a34504837128 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34504837128 a34504837128 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34504837128 a34538391560 ((3,0),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a34504837128 a34504837128 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34504837128 a35041708040 ((3,2),false) (by decide +kernel) (by decide +kernel) r104)
  · exact Or.inl (branch_weaken a34504837128 a36652320776 ((3,3),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a34504837128 a43094771720 ((4,0),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a34504837128 a34504837128 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34504837128 a171943790600 ((4,2),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a34504837128 a584260651016 ((4,3),false) (by decide +kernel) (by decide +kernel) r94)

def a8634565122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634567170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634573314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634597890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

theorem r484 : RobS (insert first (PHP 5 4)) 2 (↑a8634565122 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8634565122 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8634565122 a8634565130 (by decide +kernel) r184)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565130 ((0,1),false) (by decide +kernel) (by decide +kernel) r184)
  · exact Or.inl (branch_weaken a8634565122 a8634565154 ((0,2),false) (by decide +kernel) (by decide +kernel) r182)
  · exact Or.inl (branch_weaken a8634565122 a8634565250 ((0,3),false) (by decide +kernel) (by decide +kernel) r181)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634567170 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8634565130 a8634567170 (by decide +kernel) (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a8634565122 a8634573314 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8634565154 a8634573314 (by decide +kernel) (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a8634565122 a8634597890 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8634565250 a8634597890 (by decide +kernel) (by decide +kernel) r181))
  · exact Or.inr (branch_weaken a8634565122 a8634565122 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8768782850 ((3,1),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a8634565122 a9171436034 ((3,2),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a8634565122 a10782048770 ((3,3),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a42994303490 ((4,1),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a8634565122 a146073518594 ((4,2),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a8634565122 a558390379010 ((4,3),false) (by decide +kernel) (by decide +kernel) r96)

def a551911719018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r485 : RobS (insert first (PHP 5 4)) 2 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911719018 a551911719530 (by decide +kernel) r193)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719018 a551911719018 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719530 ((1,0),false) (by decide +kernel) (by decide +kernel) r193)
  · exact Or.inl (branch_weaken a551911719018 a551911721066 ((1,1),false) (by decide +kernel) (by decide +kernel) r192)
  · exact Or.inl (branch_weaken a551911719018 a551911727210 ((1,2),false) (by decide +kernel) (by decide +kernel) r191)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911850090 ((2,0),false) (by decide +kernel) (by decide +kernel) r163)
  · exact Or.inl (branch_weaken a551911719018 a551912243306 ((2,1),false) (by decide +kernel) (by decide +kernel) r160)
  · exact Or.inl (branch_weaken a551911719018 a551913816170 ((2,2),false) (by decide +kernel) (by decide +kernel) r157)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551945273450 ((3,0),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a551911719018 a552045936746 ((3,1),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a551911719018 a552448589930 ((3,2),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a560501653610 ((4,0),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a551911719018 a586271457386 ((4,1),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a551911719018 a689350672490 ((4,2),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a557088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false)}

def a557090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false)}

def a557600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,1),false)}

def a559136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,1),false)}

def a565280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,1),false)}

def a688160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,1),false)}

def a8945696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,3),false)}

def a537428000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,2),false)}

def a137439510560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,2),false)}

theorem r486 : RobS (insert first (PHP 5 4)) 2 (↑a557088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a557088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a557088 a557090 (by decide +kernel) (cube_mono a557090 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a557088 a557090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a557090 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a557088 a557096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557096 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a557088 a557088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557088 a557216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557216 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a557088 a557600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a557600 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a557088 a559136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a559136 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a557088 a565280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a565280 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a557088 a557088 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557088 a688160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a688160 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557088 a557088 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557088 a2654240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654240 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a557088 a8945696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945696 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a557088 a34111520 ((3,0),false) (by decide +kernel) (by decide +kernel) r165)
  · exact Or.inl (branch_weaken a557088 a134774816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774816 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a557088 a537428000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537428000 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a557088 a2148040736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040736 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a557088 a8590491680 ((4,0),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a557088 a34360295456 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360295456 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a557088 a137439510560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439510560 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a557088 a549756370976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370976 a551912243306 (by decide +kernel) r160))

def a163872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false)}

def a163880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false)}

def a164384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((2,0),false)}

def a165920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((2,0),false)}

def a172064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false)}

def a8552480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,3),false)}

def a537034784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,2),false)}

def a137439117344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,2),false)}

theorem r487 : RobS (insert first (PHP 5 4)) 2 (↑a163872 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a163872 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a163872 a163874 (by decide +kernel) (cube_mono a163874 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a163872 a163874 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163874 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a163872 a163880 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a163880 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a163872 a163872 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163872 a164000 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a164000 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a163872 a164384 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a164384 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a163872 a165920 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a165920 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a163872 a172064 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172064 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a163872 a163872 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163872 a163872 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163872 a688160 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a688160 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163872 a2261024 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261024 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a163872 a8552480 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552480 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a163872 a33718304 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718304 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a163872 a134381600 ((3,1),false) (by decide +kernel) (by decide +kernel) r167)
  · exact Or.inl (branch_weaken a163872 a537034784 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537034784 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a163872 a2147647520 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647520 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a163872 a8590098464 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098464 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a163872 a34359902240 ((4,1),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a163872 a137439117344 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439117344 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a163872 a549755977760 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977760 a551911850090 (by decide +kernel) r163))

def a2129928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false)}

def a2129930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,2),false)}

def a2130440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,2),false)}

def a2131976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,2),false)}

def a2138120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,2),false)}

def a2261000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false)}

def a10518536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((2,3),false)}

def a136347656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,1),false)}

def a34361868296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,1),false)}

theorem r488 : RobS (insert first (PHP 5 4)) 2 (↑a2129928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2129928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2129928 a2129930 (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2129928 a2129930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a2129960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129960 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2129928 a2130056 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130056 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a2129928 a2130440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130440 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2129928 a2131976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131976 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2129928 a2138120 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2138120 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a2261000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261000 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129928 a2654216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654216 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a2129928 a2129928 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129928 a10518536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518536 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2129928 a35684360 ((3,0),false) (by decide +kernel) (by decide +kernel) r166)
  · exact Or.inl (branch_weaken a2129928 a136347656 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136347656 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a2129928 a539000840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000840 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2129928 a2149613576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613576 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2129928 a8592064520 ((4,0),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a2129928 a34361868296 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361868296 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a2129928 a137441083400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083400 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a2129928 a549757943816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943816 a551913816170 (by decide +kernel) r157))

def a2129922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false)}

def a2130434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,2),false)}

def a2131970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false)}

def a2138114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,2),false)}

def a2654210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false)}

def a10518530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((2,3),false)}

def a35684354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,0),false)}

def a8592064514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,0),false)}

theorem r489 : RobS (insert first (PHP 5 4)) 2 (↑a2129922 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2129922 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2129922 a2129930 (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2129922 a2129922 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129922 a2129930 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2129922 a2129954 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129954 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2129922 a2130050 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130050 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a2129922 a2130434 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130434 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2129922 a2131970 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2129922 a2138114 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2138114 a137977962650 (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a2129922 a2129922 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129922 a2260994 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2260994 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129922 a2654210 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654210 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129922 a2129922 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129922 a10518530 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518530 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2129922 a35684354 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35684354 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a2129922 a136347650 ((3,1),false) (by decide +kernel) (by decide +kernel) r171)
  · exact Or.inl (branch_weaken a2129922 a539000834 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000834 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2129922 a2149613570 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613570 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a2129922 a8592064514 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592064514 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a2129922 a34361868290 ((4,1),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a2129922 a137441083394 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083394 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2129922 a549757943810 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943810 a551913816170 (by decide +kernel) r157))

def a8396808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false)}

def a8396810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,3),false)}

def a8397320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,3),false)}

def a8398856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,3),false)}

def a8429576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,3),false)}

def a8527880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,3),false)}

def a10493960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((2,3),false)}

def a142614536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,1),false)}

def a34368135176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,1),false)}

theorem r490 : RobS (insert first (PHP 5 4)) 2 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8396808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8396808 a8396810 (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) r191))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8396808 a8396810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8396840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396840 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8396808 a8396936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396936 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a8396808 a8397320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8397320 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a8396808 a8398856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398856 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a8429576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8429576 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8396808 a8527880 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527880 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a8396808 a8921096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921096 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a8396808 a10493960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10493960 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8396808 a8396808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396808 a41951240 ((3,0),false) (by decide +kernel) (by decide +kernel) r168)
  · exact Or.inl (branch_weaken a8396808 a142614536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142614536 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a8396808 a545267720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267720 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8396808 a2155880456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880456 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a8396808 a8598331400 ((4,0),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a8396808 a34368135176 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368135176 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a8396808 a137447350280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350280 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8396808 a549764210696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210696 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))

def a8396802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false)}

def a8397314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,3),false)}

def a8398850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false)}

def a8429570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,3),false)}

def a8921090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,3),false)}

def a10493954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((2,3),false)}

def a41951234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,0),false)}

def a8598331394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,0),false)}

theorem r491 : RobS (insert first (PHP 5 4)) 2 (↑a8396802 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8396802 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8396802 a8396810 (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) r191))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8396802 a8396802 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396802 a8396810 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8396802 a8396834 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396834 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8396802 a8396930 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396930 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8396802 a8397314 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8397314 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8396802 a8398850 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398850 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8396802 a8396802 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396802 a8429570 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8429570 a551911727210 (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a8396802 a8527874 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527874 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a8396802 a8921090 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921090 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a8396802 a10493954 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10493954 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8396802 a8396802 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396802 a41951234 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41951234 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8396802 a142614530 ((3,1),false) (by decide +kernel) (by decide +kernel) r174)
  · exact Or.inl (branch_weaken a8396802 a545267714 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267714 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8396802 a2155880450 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880450 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8396802 a8598331394 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598331394 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8396802 a34368135170 ((4,1),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a8396802 a137447350274 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350274 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a8396802 a549764210690 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210690 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))

def a163848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false)}

def a164360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,0),false)}

def a165896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false)}

def a172040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false)}

def a8552456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,3),false)}

def a134381576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,1),false)}

def a34359902216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,1),false)}

theorem r492 : RobS (insert first (PHP 5 4)) 2 (↑a163848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a163848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a163848 a163850 (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a163848 a163850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163850 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a163848 a163848 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a163880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a163880 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a163848 a163976 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a163976 a8623653545 (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a163848 a164360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a164360 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a163848 a165896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a165896 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a163848 a172040 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172040 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a163848 a163848 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a163848 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a163848 a688136 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a688136 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a163848 a2261000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261000 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a163848 a8552456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552456 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a163848 a33718280 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33718280 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a163848 a134381576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381576 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a163848 a537034760 ((3,2),false) (by decide +kernel) (by decide +kernel) r169)
  · exact Or.inl (branch_weaken a163848 a2147647496 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647496 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a163848 a8590098440 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098440 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a163848 a34359902216 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359902216 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a163848 a137439117320 ((4,2),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a163848 a549755977736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977736 a551911850090 (by decide +kernel) r163))

def a139272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false)}

def a139400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,0),false)}

def a139784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false),((2,0),false)}

def a141320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false)}

def a2236424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,2),false)}

def a134357000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,1),false)}

def a34359877640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((4,1),false)}

theorem r493 : RobS (insert first (PHP 5 4)) 2 (↑a139272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139272 a139274 (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) r164))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139272 a139274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139274 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a139272 a139272 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a139304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139304 a8623628969 (by decide +kernel) r201))
  · exact Or.inl (branch_weaken a139272 a139400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139400 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a139272 a139784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139784 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a139272 a141320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a141320 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a139272 a139272 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a172040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a172040 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a139272 a139272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139272 a663560 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a663560 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a139272 a2236424 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2236424 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a139272 a8527880 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527880 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a139272 a33693704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33693704 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a139272 a134357000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134357000 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a139272 a537010184 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537010184 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a139272 a2147622920 ((3,3),false) (by decide +kernel) (by decide +kernel) r170)
  · exact Or.inl (branch_weaken a139272 a8590073864 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590073864 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a139272 a34359877640 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359877640 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a139272 a137439092744 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092744 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a139272 a549755953160 ((4,3),false) (by decide +kernel) (by decide +kernel) r126)

def a557058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false)}

def a557570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,1),false)}

def a559106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,1),false)}

def a565250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false)}

def a8945666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,3),false)}

def a34111490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,0),false)}

def a8590491650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,0),false)}

theorem r494 : RobS (insert first (PHP 5 4)) 2 (↑a557058 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a557058 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a557058 a557066 (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a557058 a557058 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a557066 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557066 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a557058 a557090 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a557090 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a557058 a557186 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a557186 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a557058 a557570 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a557570 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a557058 a559106 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a559106 a34494515366 (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a557058 a565250 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a565250 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a557058 a557058 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a688130 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a688130 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a557058 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a557058 a2654210 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654210 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a557058 a8945666 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945666 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a557058 a34111490 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111490 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a557058 a134774786 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774786 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a557058 a537427970 ((3,2),false) (by decide +kernel) (by decide +kernel) r172)
  · exact Or.inl (branch_weaken a557058 a2148040706 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040706 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a557058 a8590491650 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491650 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a557058 a34360295426 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360295426 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a557058 a137439510530 ((4,2),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a557058 a549756370946 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370946 a551912243306 (by decide +kernel) r160))

def a532482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false)}

def a532610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,1),false)}

def a532994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,1),false)}

def a534530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,1),false)}

def a2629634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((2,2),false)}

def a34086914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,0),false)}

def a8590467074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((4,0),false)}

theorem r495 : RobS (insert first (PHP 5 4)) 2 (↑a532482 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a532482 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a532482 a532490 (by decide +kernel) (cube_mono a532490 a137978454170 (by decide +kernel) r161))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a532482 a532482 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a532482 a532490 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532490 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a532482 a532514 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a532514 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a532482 a532610 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a532610 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a532482 a532994 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a532994 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a532482 a534530 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a534530 a34494490790 (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a532482 a532482 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a532482 a565250 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a565250 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a532482 a663554 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a663554 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a532482 a532482 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a532482 a2629634 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2629634 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a532482 a8921090 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921090 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a532482 a34086914 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34086914 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a532482 a134750210 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134750210 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a532482 a537403394 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537403394 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a532482 a2148016130 ((3,3),false) (by decide +kernel) (by decide +kernel) r176)
  · exact Or.inl (branch_weaken a532482 a8590467074 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590467074 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a532482 a34360270850 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360270850 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a532482 a137439485954 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439485954 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a532482 a549756346370 ((4,3),false) (by decide +kernel) (by decide +kernel) r128)

#print axioms r495

end RUPResearch.KernelDominance6
