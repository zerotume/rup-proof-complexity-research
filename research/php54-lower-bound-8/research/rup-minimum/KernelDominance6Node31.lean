import KernelDominance6Node30

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137977929882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r496 : RobS (insert first (PHP 5 4)) 2 (↑a137977929882 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137977929882 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977929882 a137977930394 (by decide +kernel) r196)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977929882 a137977929882 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977930394 ((1,0),false) (by decide +kernel) (by decide +kernel) r196)
  · exact Or.inl (branch_weaken a137977929882 a137977931930 ((1,1),false) (by decide +kernel) (by decide +kernel) r195)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977962650 ((1,3),false) (by decide +kernel) (by decide +kernel) r194)
  · exact Or.inl (branch_weaken a137977929882 a137978060954 ((2,0),false) (by decide +kernel) (by decide +kernel) r164)
  · exact Or.inl (branch_weaken a137977929882 a137978454170 ((2,1),false) (by decide +kernel) (by decide +kernel) r161)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137986318490 ((2,3),false) (by decide +kernel) (by decide +kernel) r158)
  · exact Or.inl (branch_weaken a137977929882 a138011484314 ((3,0),false) (by decide +kernel) (by decide +kernel) r149)
  · exact Or.inl (branch_weaken a137977929882 a138112147610 ((3,1),false) (by decide +kernel) (by decide +kernel) r146)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a140125413530 ((3,3),false) (by decide +kernel) (by decide +kernel) r135)
  · exact Or.inl (branch_weaken a137977929882 a146567864474 ((4,0),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a137977929882 a172337668250 ((4,1),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a687733743770 ((4,3),false) (by decide +kernel) (by decide +kernel) r129)

def a34494482598 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

theorem r497 : RobS (insert first (PHP 5 4)) 2 (↑a34494482598 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34494482598 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34494482598 a34494483110 (by decide +kernel) r200)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34494482598 a34494482598 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a34494482598 a34494482598 ((0,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494482598 a34494482598 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494482598 a34494482598 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494482598 a34494483110 ((1,0),false) (by decide +kernel) (by decide +kernel) r200)
  · exact Or.inl (branch_weaken a34494482598 a34494482598 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494482598 a34494490790 ((1,2),false) (by decide +kernel) (by decide +kernel) r199)
  · exact Or.inl (branch_weaken a34494482598 a34494515366 ((1,3),false) (by decide +kernel) (by decide +kernel) r197)
  · exact Or.inl (branch_weaken a34494482598 a34494613670 ((2,0),false) (by decide +kernel) (by decide +kernel) r188)
  · exact Or.inl (branch_weaken a34494482598 a34494482598 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494482598 a34496579750 ((2,2),false) (by decide +kernel) (by decide +kernel) r187)
  · exact Or.inl (branch_weaken a34494482598 a34502871206 ((2,3),false) (by decide +kernel) (by decide +kernel) r185)
  · exact Or.inl (branch_weaken a34494482598 a34528037030 ((3,0),false) (by decide +kernel) (by decide +kernel) r150)
  · exact Or.inl (branch_weaken a34494482598 a34494482598 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494482598 a35031353510 ((3,2),false) (by decide +kernel) (by decide +kernel) r147)
  · exact Or.inl (branch_weaken a34494482598 a36641966246 ((3,3),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a34494482598 a43084417190 ((4,0),false) (by decide +kernel) (by decide +kernel) r142)
  · exact Or.inl (branch_weaken a34494482598 a34494482598 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34494482598 a171933436070 ((4,2),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a34494482598 a584250296486 ((4,3),false) (by decide +kernel) (by decide +kernel) r136)

def a8623620777 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false)}

theorem r498 : RobS (insert first (PHP 5 4)) 2 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623620777 a8623622825 (by decide +kernel) r202)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623620777 a8623620777 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623622825 ((1,1),false) (by decide +kernel) (by decide +kernel) r202)
  · exact Or.inl (branch_weaken a8623620777 a8623628969 ((1,2),false) (by decide +kernel) (by decide +kernel) r201)
  · exact Or.inl (branch_weaken a8623620777 a8623653545 ((1,3),false) (by decide +kernel) (by decide +kernel) r198)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8624145065 ((2,1),false) (by decide +kernel) (by decide +kernel) r190)
  · exact Or.inl (branch_weaken a8623620777 a8625717929 ((2,2),false) (by decide +kernel) (by decide +kernel) r189)
  · exact Or.inl (branch_weaken a8623620777 a8632009385 ((2,3),false) (by decide +kernel) (by decide +kernel) r186)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8757838505 ((3,1),false) (by decide +kernel) (by decide +kernel) r155)
  · exact Or.inl (branch_weaken a8623620777 a9160491689 ((3,2),false) (by decide +kernel) (by decide +kernel) r154)
  · exact Or.inl (branch_weaken a8623620777 a10771104425 ((3,3),false) (by decide +kernel) (by decide +kernel) r151)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a42983359145 ((4,1),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a8623620777 a146062574249 ((4,2),false) (by decide +kernel) (by decide +kernel) r140)
  · exact Or.inl (branch_weaken a8623620777 a558379434665 ((4,3),false) (by decide +kernel) (by decide +kernel) r139)

def a8390658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false)}

def a8390690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false)}

def a8391170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false)}

def a8423426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false)}

def a8914946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false)}

def a10487810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false)}

def a41945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false)}

def a8598325250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false)}

theorem r499 : RobS (insert first (PHP 5 4)) 2 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8390658 a8390666 (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r192))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8390658 a8390658 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8390666 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a8390658 a8390690 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390690 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a8390658 a8390786 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390786 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8390658 a8391170 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8391170 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8398850 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398850 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8390658 a8423426 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8423426 a551911721066 (by decide +kernel) r192))
  · exact Or.inl (branch_weaken a8390658 a8521730 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521730 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a8390658 a8914946 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8914946 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8390658 a10487810 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a41945090 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41945090 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8390658 a142608386 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608386 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8390658 a545261570 ((3,2),false) (by decide +kernel) (by decide +kernel) r175)
  · exact Or.inl (branch_weaken a8390658 a2155874306 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155874306 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a8390658 a8598325250 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598325250 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8390658 a34368129026 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368129026 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8390658 a137447344130 ((4,2),false) (by decide +kernel) (by decide +kernel) r173)
  · exact Or.inl (branch_weaken a8390658 a549764204546 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))

def a2099202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false)}

def a2099330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false)}

def a2099714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false)}

def a2107394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false)}

def a2623490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false)}

def a35653634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false)}

def a8592033794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false)}

theorem r500 : RobS (insert first (PHP 5 4)) 2 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099202 a2099210 (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) r195))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099202 a2099202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2099202 a2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2099202 a2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099330 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2099202 a2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099714 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2107394 a137977931930 (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a2099202 a2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2099202 a2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a2099202 a2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623490 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a2099202 a35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653634 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a2099202 a136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2099202 a538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2099202 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) r178)
  · exact Or.inl (branch_weaken a2099202 a8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033794 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a2099202 a34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361837570 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2099202 a137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a2099202 a549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) r177)

def a687194767360 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false),((4,3),false)}

def a687194767362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false),((4,3),false)}

def a687194767368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false),((4,3),false)}

def a687194767872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,2),false),((4,3),false)}

def a687194769408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,2),false),((4,3),false)}

def a687194775552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,2),false),((4,3),false)}

def a687194800128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,2),false),((4,3),false)}

def a687194898432 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,2),false),((4,3),false)}

def a687195291648 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,2),false),((4,3),false)}

def a687228321792 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,2),false),((4,3),false)}

def a687328985088 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,2),false),((4,3),false)}

def a713099315208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r501 : RobS (insert first (PHP 5 4)) 3 (↑a687194767360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a687194767360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687194767360 a687194767362 (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687194767360 a687194767362 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a687194767360 a687194767368 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a687194767360 a687194767392 ((0,2),false) (by decide +kernel) (by decide +kernel) r311)
  · exact Or.inl (branch_weaken a687194767360 a687194767488 ((0,3),false) (by decide +kernel) (by decide +kernel) r299)
  · exact Or.inl (branch_weaken a687194767360 a687194767872 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767872 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a687194767360 a687194769408 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769408 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a687194767360 a687194775552 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687194767392 a687194775552 (by decide +kernel) (by decide +kernel) r311))
  · exact Or.inl (branch_weaken a687194767360 a687194800128 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687194767488 a687194800128 (by decide +kernel) (by decide +kernel) r299))
  · exact Or.inl (branch_weaken a687194767360 a687194898432 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898432 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a687194767360 a687195291648 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a687194767360 a687196864512 ((2,2),false) (by decide +kernel) (by decide +kernel) r239)
  · exact Or.inl (branch_weaken a687194767360 a687203155968 ((2,3),false) (by decide +kernel) (by decide +kernel) r227)
  · exact Or.inl (branch_weaken a687194767360 a687228321792 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321792 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a687194767360 a687328985088 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985088 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a687194767360 a687731638272 ((3,2),false) (by decide +kernel) (by decide +kernel) r206)
  · exact Or.inl (branch_weaken a687194767360 a689342251008 ((3,3),false) (by decide +kernel) (by decide +kernel) r203)
  · exact Or.inl (branch_weaken a687194767360 a713099315208 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a687194767360 a725883159042 ((4,1),false) (by decide +kernel) (by decide +kernel) r479)
  · exact Or.inl (branch_weaken a687194767360 a687194767360 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767360 a687194767360 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a584115552256 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false),((4,3),false)}

def a584115552258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false),((4,3),false)}

def a584115552288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,1),false),((4,3),false)}

def a584115552768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,1),false),((4,3),false)}

def a584115554304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,1),false),((4,3),false)}

def a584115560448 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,1),false),((4,3),false)}

def a584115585024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,1),false),((4,3),false)}

def a584115683328 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,1),false),((4,3),false)}

def a584117649408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,1),false),((4,3),false)}

def a584149106688 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false),((4,3),false)}

def a584652423168 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,1),false),((4,3),false)}

def a661963939872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r502 : RobS (insert first (PHP 5 4)) 3 (↑a584115552256 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a584115552256 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584115552256 a584115552258 (by decide +kernel) (cube_mono a584115552258 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584115552256 a584115552258 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552258 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a584115552256 a584115552264 ((0,1),false) (by decide +kernel) (by decide +kernel) r320)
  · exact Or.inl (branch_weaken a584115552256 a584115552288 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552288 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a584115552256 a584115552384 ((0,3),false) (by decide +kernel) (by decide +kernel) r300)
  · exact Or.inl (branch_weaken a584115552256 a584115552768 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552768 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a584115552256 a584115554304 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584115552264 a584115554304 (by decide +kernel) (by decide +kernel) r320))
  · exact Or.inl (branch_weaken a584115552256 a584115560448 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115560448 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a584115552256 a584115585024 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584115552384 a584115585024 (by decide +kernel) (by decide +kernel) r300))
  · exact Or.inl (branch_weaken a584115552256 a584115683328 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683328 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a584115552256 a584116076544 ((2,1),false) (by decide +kernel) (by decide +kernel) r248)
  · exact Or.inl (branch_weaken a584115552256 a584117649408 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649408 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a584115552256 a584123940864 ((2,3),false) (by decide +kernel) (by decide +kernel) r228)
  · exact Or.inl (branch_weaken a584115552256 a584149106688 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106688 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a584115552256 a584249769984 ((3,1),false) (by decide +kernel) (by decide +kernel) r213)
  · exact Or.inl (branch_weaken a584115552256 a584652423168 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423168 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a584115552256 a586263035904 ((3,3),false) (by decide +kernel) (by decide +kernel) r204)
  · exact Or.inl (branch_weaken a584115552256 a661963939872 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a584115552256 a584115552256 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584115552256 a725883159042 ((4,2),false) (by decide +kernel) (by decide +kernel) r479)
  · exact Or.inl (branch_weaken a584115552256 a584115552256 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a171798691840 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false),((4,2),false)}

def a171798691842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false),((4,2),false)}

def a171798691968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false),((4,2),false)}

def a171798692352 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,1),false),((4,2),false)}

def a171798693888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,1),false),((4,2),false)}

def a171798700032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,1),false),((4,2),false)}

def a171798724608 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,1),false),((4,2),false)}

def a171798822912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,1),false),((4,2),false)}

def a171807080448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,1),false),((4,2),false)}

def a171832246272 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false),((4,2),false)}

def a173946175488 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false),((4,2),false)}

def a457422438528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r503 : RobS (insert first (PHP 5 4)) 3 (↑a171798691840 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a171798691840 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171798691840 a171798691842 (by decide +kernel) (cube_mono a171798691842 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171798691840 a171798691842 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691842 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a171798691840 a171798691848 ((0,1),false) (by decide +kernel) (by decide +kernel) r321)
  · exact Or.inl (branch_weaken a171798691840 a171798691872 ((0,2),false) (by decide +kernel) (by decide +kernel) r312)
  · exact Or.inl (branch_weaken a171798691840 a171798691968 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691968 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a171798691840 a171798692352 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798692352 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a171798691840 a171798693888 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171798691848 a171798693888 (by decide +kernel) (by decide +kernel) r321))
  · exact Or.inl (branch_weaken a171798691840 a171798700032 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171798691872 a171798700032 (by decide +kernel) (by decide +kernel) r312))
  · exact Or.inl (branch_weaken a171798691840 a171798724608 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798724608 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a171798691840 a171798822912 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798822912 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a171798691840 a171799216128 ((2,1),false) (by decide +kernel) (by decide +kernel) r249)
  · exact Or.inl (branch_weaken a171798691840 a171800788992 ((2,2),false) (by decide +kernel) (by decide +kernel) r240)
  · exact Or.inl (branch_weaken a171798691840 a171807080448 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080448 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a171798691840 a171832246272 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246272 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a171798691840 a171932909568 ((3,1),false) (by decide +kernel) (by decide +kernel) r214)
  · exact Or.inl (branch_weaken a171798691840 a172335562752 ((3,2),false) (by decide +kernel) (by decide +kernel) r207)
  · exact Or.inl (branch_weaken a171798691840 a173946175488 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a171798691840 a457422438528 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a171798691840 a171798691840 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691840 a171798691840 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691840 a725883159042 ((4,3),false) (by decide +kernel) (by decide +kernel) r479)

def a558345748480 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false),((4,3),false)}

def a558345748488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,3),false)}

def a558345748512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false),((4,3),false)}

def a558345748992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false),((4,3),false)}

def a558345750528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false),((4,3),false)}

def a558345756672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false),((4,3),false)}

def a558345781248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false),((4,3),false)}

def a558346272768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,3),false)}

def a558347845632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false),((4,3),false)}

def a558479966208 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,3),false)}

def a558882619392 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false),((4,3),false)}

theorem r504 : RobS (insert first (PHP 5 4)) 3 (↑a558345748480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a558345748480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748480 a558345748482 (by decide +kernel) r322)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748480 a558345748482 ((0,0),false) (by decide +kernel) (by decide +kernel) r322)
  · exact Or.inl (branch_weaken a558345748480 a558345748488 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345748512 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748512 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345748608 ((0,3),false) (by decide +kernel) (by decide +kernel) r301)
  · exact Or.inl (branch_weaken a558345748480 a558345748992 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558345748482 a558345748992 (by decide +kernel) (by decide +kernel) r322))
  · exact Or.inl (branch_weaken a558345748480 a558345750528 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750528 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345756672 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756672 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345781248 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558345748608 a558345781248 (by decide +kernel) (by decide +kernel) r301))
  · exact Or.inl (branch_weaken a558345748480 a558345879552 ((2,0),false) (by decide +kernel) (by decide +kernel) r250)
  · exact Or.inl (branch_weaken a558345748480 a558346272768 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558347845632 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845632 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558354137088 ((2,3),false) (by decide +kernel) (by decide +kernel) r229)
  · exact Or.inl (branch_weaken a558345748480 a558379302912 ((3,0),false) (by decide +kernel) (by decide +kernel) r215)
  · exact Or.inl (branch_weaken a558345748480 a558479966208 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558882619392 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619392 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a560493232128 ((3,3),false) (by decide +kernel) (by decide +kernel) r205)
  · exact Or.inl (branch_weaken a558345748480 a558345748480 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748480 a661963939872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a558345748480 a713099315208 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a558345748480 a558345748480 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146028888064 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false),((4,2),false)}

def a146028888072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,2),false)}

def a146028888192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,2),false)}

def a146028888576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false),((4,2),false)}

def a146028890112 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false),((4,2),false)}

def a146028896256 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false),((4,2),false)}

def a146028920832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false),((4,2),false)}

def a146029412352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,2),false)}

def a146037276672 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false),((4,2),false)}

def a146163105792 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,2),false)}

def a148176371712 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,2),false)}

theorem r505 : RobS (insert first (PHP 5 4)) 3 (↑a146028888064 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a146028888064 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146028888064 a146028888066 (by decide +kernel) r323)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146028888064 a146028888066 ((0,0),false) (by decide +kernel) (by decide +kernel) r323)
  · exact Or.inl (branch_weaken a146028888064 a146028888072 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146028888096 ((0,2),false) (by decide +kernel) (by decide +kernel) r313)
  · exact Or.inl (branch_weaken a146028888064 a146028888192 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888192 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146028888576 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146028888066 a146028888576 (by decide +kernel) (by decide +kernel) r323))
  · exact Or.inl (branch_weaken a146028888064 a146028890112 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890112 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146028896256 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146028888096 a146028896256 (by decide +kernel) (by decide +kernel) r313))
  · exact Or.inl (branch_weaken a146028888064 a146028920832 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920832 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146029019136 ((2,0),false) (by decide +kernel) (by decide +kernel) r251)
  · exact Or.inl (branch_weaken a146028888064 a146029412352 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412352 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146030985216 ((2,2),false) (by decide +kernel) (by decide +kernel) r241)
  · exact Or.inl (branch_weaken a146028888064 a146037276672 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276672 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146062442496 ((3,0),false) (by decide +kernel) (by decide +kernel) r216)
  · exact Or.inl (branch_weaken a146028888064 a146163105792 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105792 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146565758976 ((3,2),false) (by decide +kernel) (by decide +kernel) r208)
  · exact Or.inl (branch_weaken a146028888064 a148176371712 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371712 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146028888064 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888064 a457422438528 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a146028888064 a146028888064 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888064 a713099315208 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35)))

def a42949672960 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false),((4,1),false)}

def a42949672992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false),((4,1),false)}

def a42949673088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,1),false)}

def a42949673472 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false),((4,1),false)}

def a42949675008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false),((4,1),false)}

def a42949681152 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false),((4,1),false)}

def a42949705728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false),((4,1),false)}

def a42951770112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false),((4,1),false)}

def a42958061568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false),((4,1),false)}

def a43486543872 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false),((4,1),false)}

def a45097156608 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,1),false)}

theorem r506 : RobS (insert first (PHP 5 4)) 3 (↑a42949672960 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a42949672960 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42949672960 a42949672962 (by decide +kernel) r325)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42949672960 a42949672962 ((0,0),false) (by decide +kernel) (by decide +kernel) r325)
  · exact Or.inl (branch_weaken a42949672960 a42949672968 ((0,1),false) (by decide +kernel) (by decide +kernel) r324)
  · exact Or.inl (branch_weaken a42949672960 a42949672992 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949672992 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949673088 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673088 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949673472 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42949672962 a42949673472 (by decide +kernel) (by decide +kernel) r325))
  · exact Or.inl (branch_weaken a42949672960 a42949675008 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42949672968 a42949675008 (by decide +kernel) (by decide +kernel) r324))
  · exact Or.inl (branch_weaken a42949672960 a42949681152 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949681152 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949705728 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949804032 ((2,0),false) (by decide +kernel) (by decide +kernel) r253)
  · exact Or.inl (branch_weaken a42949672960 a42950197248 ((2,1),false) (by decide +kernel) (by decide +kernel) r252)
  · exact Or.inl (branch_weaken a42949672960 a42951770112 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770112 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42958061568 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061568 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42983227392 ((3,0),false) (by decide +kernel) (by decide +kernel) r218)
  · exact Or.inl (branch_weaken a42949672960 a43083890688 ((3,1),false) (by decide +kernel) (by decide +kernel) r217)
  · exact Or.inl (branch_weaken a42949672960 a43486543872 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543872 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a45097156608 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156608 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949672960 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672960 a42949672960 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672960 a457422438528 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a42949672960 a661963939872 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35)))

def a551903297536 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,3),false)}

def a551903297538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,3),false)}

def a551903297544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,3),false)}

def a551903297568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,3),false)}

def a551903297664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,3),false)}

def a551903298048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,3),false)}

def a551903299584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,3),false)}

def a551903305728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,3),false)}

def a551903330304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,3),false)}

def a551903428608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,3),false)}

def a551903821824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,3),false)}

def a551905394688 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,3),false)}

def a551910277248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911686144 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,3),false)}

def a551911713408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

theorem r507 : RobS (insert first (PHP 5 4)) 3 (↑a551903297536 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a551903297536 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551903297536 a551903297538 (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551903297536 a551903297538 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a551903297536 a551903297544 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a551903297536 a551903297568 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297568 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a551903297536 a551903297664 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a551903297536 a551903298048 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903298048 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a551903297536 a551903299584 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903299584 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a551903297536 a551903305728 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305728 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r485)))
  · exact Or.inl (branch_weaken a551903297536 a551903330304 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903330304 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a551903297536 a551903428608 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551903821824 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551905394688 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394688 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551911686144 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911686144 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a551903297536 a551936851968 ((3,0),false) (by decide +kernel) (by decide +kernel) r212)
  · exact Or.inl (branch_weaken a551903297536 a552037515264 ((3,1),false) (by decide +kernel) (by decide +kernel) r211)
  · exact Or.inl (branch_weaken a551903297536 a552440168448 ((3,2),false) (by decide +kernel) (by decide +kernel) r209)
  · exact Or.inl (branch_weaken a551903297536 a551903297536 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551903297536 a560493232128 ((4,0),false) (by decide +kernel) (by decide +kernel) r205)
  · exact Or.inl (branch_weaken a551903297536 a586263035904 ((4,1),false) (by decide +kernel) (by decide +kernel) r204)
  · exact Or.inl (branch_weaken a551903297536 a689342251008 ((4,2),false) (by decide +kernel) (by decide +kernel) r203)
  · exact Or.inl (branch_weaken a551903297536 a551903297536 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a139586437120 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,2),false)}

def a139586437152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,2),false)}

def a139586437248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,2),false)}

def a139586437632 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,2),false)}

def a139586439168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,2),false)}

def a139586445312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,2),false)}

def a139586469888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,2),false)}

def a139588534272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,2),false)}

def a139594825728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,2),false)}

def a139619991552 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,2),false)}

def a139720654848 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,2),false)}

def a140024750112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r508 : RobS (insert first (PHP 5 4)) 3 (↑a139586437120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a139586437120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586437120 a139586437122 (by decide +kernel) r338)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586437120 a139586437122 ((0,0),false) (by decide +kernel) (by decide +kernel) r338)
  · exact Or.inl (branch_weaken a139586437120 a139586437128 ((0,1),false) (by decide +kernel) (by decide +kernel) r337)
  · exact Or.inl (branch_weaken a139586437120 a139586437152 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437152 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586437248 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437248 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586437632 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586437122 a139586437632 (by decide +kernel) (by decide +kernel) r338))
  · exact Or.inl (branch_weaken a139586437120 a139586439168 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586437128 a139586439168 (by decide +kernel) (by decide +kernel) r337))
  · exact Or.inl (branch_weaken a139586437120 a139586445312 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586469888 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469888 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586568192 ((2,0),false) (by decide +kernel) (by decide +kernel) r269)
  · exact Or.inl (branch_weaken a139586437120 a139586961408 ((2,1),false) (by decide +kernel) (by decide +kernel) r268)
  · exact Or.inl (branch_weaken a139586437120 a139588534272 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534272 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139594825728 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139619991552 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991552 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139720654848 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654848 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a140123308032 ((3,2),false) (by decide +kernel) (by decide +kernel) r210)
  · exact Or.inl (branch_weaken a139586437120 a139586437120 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437120 a148176371712 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371712 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a173946175488 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586437120 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437120 a689342251008 ((4,3),false) (by decide +kernel) (by decide +kernel) r203)

def a36507222016 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false)}

def a36507222024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,1),false)}

def a36507222144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,1),false)}

def a36507222528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,1),false)}

def a36507224064 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,1),false)}

def a36507230208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,1),false)}

def a36507254784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,1),false)}

def a36507746304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,1),false)}

def a36515610624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,1),false)}

def a36540776448 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,1),false)}

def a37044092928 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,1),false)}

theorem r509 : RobS (insert first (PHP 5 4)) 3 (↑a36507222016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a36507222016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36507222016 a36507222018 (by decide +kernel) r340)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36507222016 a36507222018 ((0,0),false) (by decide +kernel) (by decide +kernel) r340)
  · exact Or.inl (branch_weaken a36507222016 a36507222024 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222024 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a36507222016 a36507222048 ((0,2),false) (by decide +kernel) (by decide +kernel) r332)
  · exact Or.inl (branch_weaken a36507222016 a36507222144 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507222144 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a36507222016 a36507222528 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36507222018 a36507222528 (by decide +kernel) (by decide +kernel) r340))
  · exact Or.inl (branch_weaken a36507222016 a36507224064 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507224064 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a36507222016 a36507230208 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36507222048 a36507230208 (by decide +kernel) (by decide +kernel) r332))
  · exact Or.inl (branch_weaken a36507222016 a36507254784 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507254784 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a36507222016 a36507353088 ((2,0),false) (by decide +kernel) (by decide +kernel) r271)
  · exact Or.inl (branch_weaken a36507222016 a36507746304 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507746304 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a36507222016 a36509319168 ((2,2),false) (by decide +kernel) (by decide +kernel) r260)
  · exact Or.inl (branch_weaken a36507222016 a36515610624 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515610624 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a36507222016 a36540776448 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776448 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a36507222016 a36641439744 ((3,1),false) (by decide +kernel) (by decide +kernel) r219)
  · exact Or.inl (branch_weaken a36507222016 a37044092928 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044092928 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a36507222016 a36507222016 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507222016 a45097156608 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156608 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a36507222016 a36507222016 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507222016 a173946175488 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a36507222016 a586263035904 ((4,3),false) (by decide +kernel) (by decide +kernel) r204)

def a10737418240 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false)}

def a10737418242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false)}

def a10737418368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,3),false),((4,0),false)}

def a10737418752 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false),((4,0),false)}

def a10737420288 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false),((4,0),false)}

def a10737426432 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false),((4,0),false)}

def a10737451008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false),((4,0),false)}

def a10737549312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,0),false)}

def a10745806848 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,3),false),((4,0),false)}

def a10871635968 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,0),false)}

def a11274289152 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,0),false)}

theorem r510 : RobS (insert first (PHP 5 4)) 3 (↑a10737418240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10737418240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737418240 a10737418242 (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737418240 a10737418242 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a10737418240 a10737418248 ((0,1),false) (by decide +kernel) (by decide +kernel) r339)
  · exact Or.inl (branch_weaken a10737418240 a10737418272 ((0,2),false) (by decide +kernel) (by decide +kernel) r333)
  · exact Or.inl (branch_weaken a10737418240 a10737418368 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a10737418752 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418752 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a10737418240 a10737420288 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10737418248 a10737420288 (by decide +kernel) (by decide +kernel) r339))
  · exact Or.inl (branch_weaken a10737418240 a10737426432 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10737418272 a10737426432 (by decide +kernel) (by decide +kernel) r333))
  · exact Or.inl (branch_weaken a10737418240 a10737451008 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451008 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a10737549312 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549312 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a10737418240 a10737942528 ((2,1),false) (by decide +kernel) (by decide +kernel) r270)
  · exact Or.inl (branch_weaken a10737418240 a10739515392 ((2,2),false) (by decide +kernel) (by decide +kernel) r261)
  · exact Or.inl (branch_weaken a10737418240 a10745806848 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a10770972672 ((3,0),false) (by decide +kernel) (by decide +kernel) r220)
  · exact Or.inl (branch_weaken a10737418240 a10871635968 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635968 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a10737418240 a11274289152 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289152 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a10737418240 a10737418240 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418240 a10737418240 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418240 a45097156608 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097156608 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a148176371712 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371712 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a560493232128 ((4,3),false) (by decide +kernel) (by decide +kernel) r205)

def a550292684800 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,3),false)}

def a550292684832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,3),false)}

def a550292684928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,3),false)}

def a550292685312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,3),false)}

def a550292686848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,3),false)}

def a550292692992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,3),false)}

def a550292717568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,3),false)}

def a550294781952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,3),false)}

def a550301073408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,3),false)}

def a550326239232 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,3),false)}

def a550426902528 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,3),false)}

def a551542620288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

theorem r511 : RobS (insert first (PHP 5 4)) 3 (↑a550292684800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a550292684800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292684800 a550292684802 (by decide +kernel) r354)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292684800 a550292684802 ((0,0),false) (by decide +kernel) (by decide +kernel) r354)
  · exact Or.inl (branch_weaken a550292684800 a550292684808 ((0,1),false) (by decide +kernel) (by decide +kernel) r348)
  · exact Or.inl (branch_weaken a550292684800 a550292684832 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684832 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a550292684928 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a550292685312 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550292684802 a550292685312 (by decide +kernel) (by decide +kernel) r354))
  · exact Or.inl (branch_weaken a550292684800 a550292686848 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550292684808 a550292686848 (by decide +kernel) (by decide +kernel) r348))
  · exact Or.inl (branch_weaken a550292684800 a550292692992 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292692992 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a550292717568 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717568 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a550292815872 ((2,0),false) (by decide +kernel) (by decide +kernel) r279)
  · exact Or.inl (branch_weaken a550292684800 a550293209088 ((2,1),false) (by decide +kernel) (by decide +kernel) r273)
  · exact Or.inl (branch_weaken a550292684800 a550294781952 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781952 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a550301073408 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073408 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a550326239232 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239232 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a550426902528 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902528 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a550292684800 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684800 a552440168448 ((3,3),false) (by decide +kernel) (by decide +kernel) r209)
  · exact Or.inl (branch_weaken a550292684800 a558882619392 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619392 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a584652423168 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423168 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a550292684800 a687731638272 ((4,2),false) (by decide +kernel) (by decide +kernel) r206)
  · exact Or.inl (branch_weaken a550292684800 a550292684800 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r511

end RUPResearch.KernelDominance6
