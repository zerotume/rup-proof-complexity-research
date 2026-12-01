import KernelDominance7Node23

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2129922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false)}

def a2130434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,2),false)}

def a2138114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,2),false)}

def a10518530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((2,3),false)}

def a35684354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,0),false)}

def a8592064514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,0),false)}

def a34361868290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,1),false)}

theorem r384 : RobS (insert first (PHP 5 4)) 2 (↑a2129922 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2129922 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2129922 a2129930 (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2129922 a2129922 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129922 a2129930 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129930 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2129922 a2129954 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129954 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2129922 a2130050 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130050 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a2129922 a2130434 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130434 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2129922 a2131970 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2129922 a2138114 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2138114 a137977962650 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a2129922 a2129922 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129922 a2260994 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2260994 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129922 a2654210 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654210 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2129922 a2129922 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2129922 a10518530 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518530 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2129922 a35684354 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35684354 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a2129922 a136347650 ((3,1),false) (by decide +kernel) (by decide +kernel) r69)
  · exact Or.inl (branch_weaken a2129922 a539000834 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539000834 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2129922 a2149613570 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149613570 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2129922 a8592064514 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592064514 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a2129922 a34361868290 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361868290) (by decide +kernel) (transport p5_04213 p4_0123 a2149582850 a34361868290 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a2129922 a137441083394 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441083394 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a2129922 a549757943810 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943810 a551913816170 (by decide +kernel) r121))

def a8396802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false)}

def a8397314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,3),false)}

def a8429570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,3),false)}

def a10493954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((2,3),false)}

def a41951234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,0),false)}

def a8598331394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,0),false)}

def a34368135170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,1),false)}

theorem r385 : RobS (insert first (PHP 5 4)) 2 (↑a8396802 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8396802 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8396802 a8396810 (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) r137))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8396802 a8396802 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396802 a8396810 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396810 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8396802 a8396834 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396834 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8396802 a8396930 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396930 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8396802 a8397314 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8397314 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8396802 a8398850 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398850 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8396802 a8396802 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396802 a8429570 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8429570 a551911727210 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a8396802 a8527874 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527874 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a8396802 a8921090 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921090 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a8396802 a10493954 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10493954 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8396802 a8396802 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8396802 a41951234 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41951234 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a8396802 a142614530 ((3,1),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a8396802 a545267714 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267714 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8396802 a2155880450 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155880450 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a8396802 a8598331394 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598331394 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a8396802 a34368135170 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34368135170) (by decide +kernel) (transport p5_04123 p4_0123 a2149582850 a34368135170 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a8396802 a137447350274 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350274 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a8396802 a549764210690 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764210690 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))

def a713099315208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099315720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099323400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a713099347976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r386 : RobS (insert first (PHP 5 4)) 2 (↑a713099315208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a713099315208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a713099315208 a713099315210 (by decide +kernel) r112)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a713099315208 a713099315210 ((0,0),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a713099315208 a713099315208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315208 a713099315240 ((0,2),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a713099315208 a713099315336 ((0,3),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a713099315208 a713099315720 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a713099315210 a713099315720 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a713099315208 a713099315208 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315208 a713099323400 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a713099315240 a713099323400 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a713099315208 a713099347976 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a713099315336 a713099347976 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a713099315208 a713099446280 ((2,0),false) (by decide +kernel) (by decide +kernel) r91)
  · exact Or.inl (branch_weaken a713099315208 a713099315208 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315208 a713101412360 ((2,2),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a713099315208 a713107703816 ((2,3),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a713099315208 a713132869640 ((3,0),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a713099315208 a713099315208 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315208 a713636186120 ((3,2),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a713099315208 a715246798856 ((3,3),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a713099315208 a713099315208 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a713099315208 a713099315208 ((4,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315208 a713099315208 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a713099315208 a713099315208 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a11425415682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425417730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425423874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11425448450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45785154050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r387 : RobS (insert first (PHP 5 4)) 2 (↑a11425415682 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a11425415682 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11425415682 a11425415690 (by decide +kernel) r114)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415690 ((0,1),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a11425415682 a11425415714 ((0,2),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a11425415682 a11425415810 ((0,3),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425417730 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a11425415690 a11425417730 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a11425415682 a11425423874 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a11425415714 a11425423874 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a11425415682 a11425448450 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a11425415810 a11425448450 (by decide +kernel) (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425939970 ((2,1),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a11425415682 a11427512834 ((2,2),false) (by decide +kernel) (by decide +kernel) r81)
  · exact Or.inl (branch_weaken a11425415682 a45793542658 ((2,3),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inr (branch_weaken a11425415682 a11425415682 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a11425415682 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11425415682 a45785154050 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45785154050) (by decide +kernel) (transport p5_34012 p4_1230 a551911719530 a45785154050 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a11425415682 a148864369154 ((4,2),false) (by decide +kernel) (by decide +kernel) r75)
  · exact Or.inl (branch_weaken a11425415682 a561181229570 ((4,3),false) (by decide +kernel) (by decide +kernel) r72)

def a137985925152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985925664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985927200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a137985957920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false)}

def a172345663520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r388 : RobS (insert first (PHP 5 4)) 2 (↑a137985925152 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137985925152 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137985925152 a137985925154 (by decide +kernel) r126)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137985925152 a137985925154 ((0,0),false) (by decide +kernel) (by decide +kernel) r126)
  · exact Or.inl (branch_weaken a137985925152 a137985925160 ((0,1),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a137985925280 ((0,3),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a137985925152 a137985925664 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137985925154 a137985925664 (by decide +kernel) (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a137985925152 a137985927200 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137985925160 a137985927200 (by decide +kernel) (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a137985957920 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137985925280 a137985957920 (by decide +kernel) (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137985925152 a137985925152 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a138019479584 ((3,0),false) (by decide +kernel) (by decide +kernel) r82)
  · exact Or.inl (branch_weaken a137985925152 a138120142880 ((3,1),false) (by decide +kernel) (by decide +kernel) r79)
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a174493147168 ((3,3),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a137985925152 a146575859744 ((4,0),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a137985925152 a172345663520 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a172345663520) (by decide +kernel) (transport p5_24013 p4_1032 a551911719530 a172345663520 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137985925152 a137985925152 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137985925152 a687741739040 ((4,3),false) (by decide +kernel) (by decide +kernel) r76)

def a8634565122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634567170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634573314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a8634597890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a42994303490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r389 : RobS (insert first (PHP 5 4)) 2 (↑a8634565122 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8634565122 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8634565122 a8634565130 (by decide +kernel) r129)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565130 ((0,1),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a8634565122 a8634565154 ((0,2),false) (by decide +kernel) (by decide +kernel) r132)
  · exact Or.inl (branch_weaken a8634565122 a8634565250 ((0,3),false) (by decide +kernel) (by decide +kernel) r131)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634567170 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8634565130 a8634567170 (by decide +kernel) (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a8634565122 a8634573314 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8634565154 a8634573314 (by decide +kernel) (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a8634565122 a8634597890 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8634565250 a8634597890 (by decide +kernel) (by decide +kernel) r131))
  · exact Or.inr (branch_weaken a8634565122 a8634565122 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a8768782850 ((3,1),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a8634565122 a9171436034 ((3,2),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a8634565122 a10782048770 ((3,3),false) (by decide +kernel) (by decide +kernel) r83)
  · exact Or.inl (branch_weaken a8634565122 a8634565122 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8634565122 a42994303490 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42994303490) (by decide +kernel) (transport p5_24013 p4_1230 a551911719530 a42994303490 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8634565122 a146073518594 ((4,2),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a8634565122 a558390379010 ((4,3),false) (by decide +kernel) (by decide +kernel) r89)

def a551911719018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a586271457386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r390 : RobS (insert first (PHP 5 4)) 2 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551911719018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551911719018 a551911719530 (by decide +kernel) r139)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551911719018 a551911719018 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911719530 ((1,0),false) (by decide +kernel) (by decide +kernel) r139)
  · exact Or.inl (branch_weaken a551911719018 a551911721066 ((1,1),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a551911719018 a551911727210 ((1,2),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551911850090 ((2,0),false) (by decide +kernel) (by decide +kernel) r127)
  · exact Or.inl (branch_weaken a551911719018 a551912243306 ((2,1),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a551911719018 a551913816170 ((2,2),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a551945273450 ((3,0),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a551911719018 a552045936746 ((3,1),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a551911719018 a586808328298 ((3,2),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551911719018 a560501653610 ((4,0),false) (by decide +kernel) (by decide +kernel) r93)
  · exact Or.inl (branch_weaken a551911719018 a586271457386 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586271457386) (by decide +kernel) (transport p5_04123 p4_1023 a551911719530 a586271457386 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551911719018 a689350672490 ((4,2),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a551911719018 a551911719018 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137977929882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a172337668250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r391 : RobS (insert first (PHP 5 4)) 2 (↑a137977929882 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137977929882 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977929882 a137977930394 (by decide +kernel) r142)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977929882 a137977929882 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977930394 ((1,0),false) (by decide +kernel) (by decide +kernel) r142)
  · exact Or.inl (branch_weaken a137977929882 a137977931930 ((1,1),false) (by decide +kernel) (by decide +kernel) r141)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977962650 ((1,3),false) (by decide +kernel) (by decide +kernel) r140)
  · exact Or.inl (branch_weaken a137977929882 a137978060954 ((2,0),false) (by decide +kernel) (by decide +kernel) r128)
  · exact Or.inl (branch_weaken a137977929882 a137978454170 ((2,1),false) (by decide +kernel) (by decide +kernel) r125)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137986318490 ((2,3),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a137977929882 a138011484314 ((3,0),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a137977929882 a138112147610 ((3,1),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a140125413530 ((3,3),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a137977929882 a146567864474 ((4,0),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a137977929882 a172337668250 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a172337668250) (by decide +kernel) (transport p5_04123 p4_1032 a551911719530 a172337668250 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a687733743770 ((4,3),false) (by decide +kernel) (by decide +kernel) r104)

def a8623620777 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false)}

def a42983359145 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

theorem r392 : RobS (insert first (PHP 5 4)) 2 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8623620777 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623620777 a8623622825 (by decide +kernel) r145)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a8623620777 a8623620777 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8623622825 ((1,1),false) (by decide +kernel) (by decide +kernel) r145)
  · exact Or.inl (branch_weaken a8623620777 a8623628969 ((1,2),false) (by decide +kernel) (by decide +kernel) r144)
  · exact Or.inl (branch_weaken a8623620777 a8623653545 ((1,3),false) (by decide +kernel) (by decide +kernel) r143)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8624145065 ((2,1),false) (by decide +kernel) (by decide +kernel) r130)
  · exact Or.inl (branch_weaken a8623620777 a8625717929 ((2,2),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a8623620777 a8632009385 ((2,3),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a8757838505 ((3,1),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a8623620777 a9160491689 ((3,2),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a8623620777 a10771104425 ((3,3),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a8623620777 a8623620777 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623620777 a42983359145 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42983359145) (by decide +kernel) (transport p5_04123 p4_1230 a551911719530 a42983359145 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8623620777 a146062574249 ((4,2),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a8623620777 a558379434665 ((4,3),false) (by decide +kernel) (by decide +kernel) r110)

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

def a725883159042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r393 : RobS (insert first (PHP 5 4)) 3 (↑a687194767360 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a687194767360 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687194767360 a687194767362 (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687194767360 a687194767362 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a687194767360 a687194767368 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a687194767360 a687194767392 ((0,2),false) (by decide +kernel) (by decide +kernel) r227)
  · exact Or.inl (branch_weaken a687194767360 a687194767488 ((0,3),false) (by decide +kernel) (by decide +kernel) r218)
  · exact Or.inl (branch_weaken a687194767360 a687194767872 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767872 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_41023 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a687194767360 a687194769408 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769408 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a687194767360 a687194775552 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687194767392 a687194775552 (by decide +kernel) (by decide +kernel) r227))
  · exact Or.inl (branch_weaken a687194767360 a687194800128 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687194767488 a687194800128 (by decide +kernel) (by decide +kernel) r218))
  · exact Or.inl (branch_weaken a687194767360 a687194898432 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898432 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a687194767360 a687195291648 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291648 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a687194767360 a687196864512 ((2,2),false) (by decide +kernel) (by decide +kernel) r191)
  · exact Or.inl (branch_weaken a687194767360 a687203155968 ((2,3),false) (by decide +kernel) (by decide +kernel) r184)
  · exact Or.inl (branch_weaken a687194767360 a687228321792 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321792 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a687194767360 a687328985088 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985088 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a687194767360 a687731638272 ((3,2),false) (by decide +kernel) (by decide +kernel) r151)
  · exact Or.inl (branch_weaken a687194767360 a689342251008 ((3,3),false) (by decide +kernel) (by decide +kernel) r146)
  · exact Or.inl (branch_weaken a687194767360 a713099315208 ((4,0),false) (by decide +kernel) (by decide +kernel) r386)
  · exact Or.inl (branch_weaken a687194767360 a725883159042 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a687194767360 a687194767360 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767360 a687194767360 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

def a661963939872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r394 : RobS (insert first (PHP 5 4)) 3 (↑a558345748480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a558345748480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748480 a558345748482 (by decide +kernel) r235)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748480 a558345748482 ((0,0),false) (by decide +kernel) (by decide +kernel) r235)
  · exact Or.inl (branch_weaken a558345748480 a558345748488 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a558345748480 a558345748512 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748512 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345748608 ((0,3),false) (by decide +kernel) (by decide +kernel) r219)
  · exact Or.inl (branch_weaken a558345748480 a558345748992 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558345748482 a558345748992 (by decide +kernel) (by decide +kernel) r235))
  · exact Or.inl (branch_weaken a558345748480 a558345750528 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750528 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a558345748480 a558345756672 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756672 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345781248 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558345748608 a558345781248 (by decide +kernel) (by decide +kernel) r219))
  · exact Or.inl (branch_weaken a558345748480 a558345879552 ((2,0),false) (by decide +kernel) (by decide +kernel) r199)
  · exact Or.inl (branch_weaken a558345748480 a558346272768 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a558345748480 a558347845632 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845632 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558354137088 ((2,3),false) (by decide +kernel) (by decide +kernel) r185)
  · exact Or.inl (branch_weaken a558345748480 a558379302912 ((3,0),false) (by decide +kernel) (by decide +kernel) r154)
  · exact Or.inl (branch_weaken a558345748480 a558479966208 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966208 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a558345748480 a558882619392 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619392 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a560493232128 ((3,3),false) (by decide +kernel) (by decide +kernel) r147)
  · exact Or.inl (branch_weaken a558345748480 a558345748480 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748480 a661963939872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a558345748480 a713099315208 ((4,2),false) (by decide +kernel) (by decide +kernel) r386)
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

def a457422438528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r395 : RobS (insert first (PHP 5 4)) 3 (↑a146028888064 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a146028888064 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146028888064 a146028888066 (by decide +kernel) r236)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146028888064 a146028888066 ((0,0),false) (by decide +kernel) (by decide +kernel) r236)
  · exact Or.inl (branch_weaken a146028888064 a146028888072 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a146028888064 a146028888096 ((0,2),false) (by decide +kernel) (by decide +kernel) r228)
  · exact Or.inl (branch_weaken a146028888064 a146028888192 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888192 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146028888576 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146028888066 a146028888576 (by decide +kernel) (by decide +kernel) r236))
  · exact Or.inl (branch_weaken a146028888064 a146028890112 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890112 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a146028888064 a146028896256 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146028888096 a146028896256 (by decide +kernel) (by decide +kernel) r228))
  · exact Or.inl (branch_weaken a146028888064 a146028920832 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920832 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146029019136 ((2,0),false) (by decide +kernel) (by decide +kernel) r200)
  · exact Or.inl (branch_weaken a146028888064 a146029412352 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412352 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a146028888064 a146030985216 ((2,2),false) (by decide +kernel) (by decide +kernel) r192)
  · exact Or.inl (branch_weaken a146028888064 a146037276672 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276672 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146062442496 ((3,0),false) (by decide +kernel) (by decide +kernel) r155)
  · exact Or.inl (branch_weaken a146028888064 a146163105792 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105792 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a146028888064 a146565758976 ((3,2),false) (by decide +kernel) (by decide +kernel) r152)
  · exact Or.inl (branch_weaken a146028888064 a148176371712 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371712 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a146028888064 a146028888064 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888064 a457422438528 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a146028888064 a146028888064 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888064 a713099315208 ((4,3),false) (by decide +kernel) (by decide +kernel) r386)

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

def a586263035904 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false),((4,3),false)}

theorem r396 : RobS (insert first (PHP 5 4)) 3 (↑a551903297536 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a551903297536 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551903297536 a551903297538 (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551903297536 a551903297538 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a551903297536 a551903297544 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a551903297536 a551903297568 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297568 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a551903297536 a551903297664 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297664 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a551903297536 a551903298048 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903298048 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a551903297536 a551903299584 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903299584 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a551903297536 a551903305728 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903305728 a551911713408 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719018 a551911713408 (by decide +kernel) (by decide +kernel) r390)))
  · exact Or.inl (branch_weaken a551903297536 a551903330304 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903330304 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a551903297536 a551903428608 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428608 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551903821824 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821824 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551905394688 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394688 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a551903297536 a551911686144 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911686144 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a551903297536 a551936851968 ((3,0),false) (by decide +kernel) (by decide +kernel) r150)
  · exact Or.inl (branch_weaken a551903297536 a552037515264 ((3,1),false) (by decide +kernel) (by decide +kernel) r148)
  · exact Or.inl (branch_weaken a551903297536 a552440168448 ((3,2),false) (by decide +kernel) (by decide +kernel) r149)
  · exact Or.inl (branch_weaken a551903297536 a551903297536 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551903297536 a560493232128 ((4,0),false) (by decide +kernel) (by decide +kernel) r147)
  · exact Or.inl (branch_weaken a551903297536 a586263035904 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a586263035904) (by decide +kernel) (transport p5_43012 p4_3102 a522 a586263035904 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a551903297536 a689342251008 ((4,2),false) (by decide +kernel) (by decide +kernel) r146)
  · exact Or.inl (branch_weaken a551903297536 a551903297536 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false)}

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

def a173946175488 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false),((4,2),false)}

theorem r397 : RobS (insert first (PHP 5 4)) 3 (↑a139586437120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a139586437120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586437120 a139586437122 (by decide +kernel) r245)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586437120 a139586437122 ((0,0),false) (by decide +kernel) (by decide +kernel) r245)
  · exact Or.inl (branch_weaken a139586437120 a139586437128 ((0,1),false) (by decide +kernel) (by decide +kernel) r244)
  · exact Or.inl (branch_weaken a139586437120 a139586437152 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437152 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586437248 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437248 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586437632 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586437122 a139586437632 (by decide +kernel) (by decide +kernel) r245))
  · exact Or.inl (branch_weaken a139586437120 a139586439168 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586437128 a139586439168 (by decide +kernel) (by decide +kernel) r244))
  · exact Or.inl (branch_weaken a139586437120 a139586445312 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586445312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586469888 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586469888 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139586568192 ((2,0),false) (by decide +kernel) (by decide +kernel) r208)
  · exact Or.inl (branch_weaken a139586437120 a139586961408 ((2,1),false) (by decide +kernel) (by decide +kernel) r207)
  · exact Or.inl (branch_weaken a139586437120 a139588534272 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588534272 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139594825728 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139619991552 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991552 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a139720654848 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654848 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a140123308032 ((3,2),false) (by decide +kernel) (by decide +kernel) r153)
  · exact Or.inl (branch_weaken a139586437120 a139586437120 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437120 a148176371712 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371712 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a139586437120 a173946175488 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a173946175488) (by decide +kernel) (transport p5_43012 p4_1230 a8202 a173946175488 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a139586437120 a139586437120 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586437120 a689342251008 ((4,3),false) (by decide +kernel) (by decide +kernel) r146)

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

def a45097156608 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,1),false)}

theorem r398 : RobS (insert first (PHP 5 4)) 3 (↑a10737418240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10737418240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737418240 a10737418242 (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r387))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737418240 a10737418242 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a10737418240 a10737418248 ((0,1),false) (by decide +kernel) (by decide +kernel) r246)
  · exact Or.inl (branch_weaken a10737418240 a10737418272 ((0,2),false) (by decide +kernel) (by decide +kernel) r240)
  · exact Or.inl (branch_weaken a10737418240 a10737418368 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a10737418752 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418752 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a10737418240 a10737420288 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10737418248 a10737420288 (by decide +kernel) (by decide +kernel) r246))
  · exact Or.inl (branch_weaken a10737418240 a10737426432 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10737418272 a10737426432 (by decide +kernel) (by decide +kernel) r240))
  · exact Or.inl (branch_weaken a10737418240 a10737451008 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737451008 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a10737549312 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549312 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a10737418240 a10737942528 ((2,1),false) (by decide +kernel) (by decide +kernel) r209)
  · exact Or.inl (branch_weaken a10737418240 a10739515392 ((2,2),false) (by decide +kernel) (by decide +kernel) r206)
  · exact Or.inl (branch_weaken a10737418240 a10745806848 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806848 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a10770972672 ((3,0),false) (by decide +kernel) (by decide +kernel) r156)
  · exact Or.inl (branch_weaken a10737418240 a10871635968 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635968 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a10737418240 a11274289152 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289152 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a10737418240 a10737418240 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418240 a10737418240 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737418240 a45097156608 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a45097156608) (by decide +kernel) (transport p5_43012 p4_0132 a8202 a45097156608 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a10737418240 a148176371712 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371712 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a10737418240 a560493232128 ((4,3),false) (by decide +kernel) (by decide +kernel) r147)

def a2281701376 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false)}

def a2281701378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false)}

def a2281701408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false)}

def a2281701888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false)}

def a2281703424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false)}

def a2281709568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false)}

def a2281734144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false)}

def a2281832448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false)}

def a2283798528 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false)}

def a36641439744 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false)}

theorem r399 : RobS (insert first (PHP 5 4)) 3 (↑a2281701376 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2281701376 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701376 a2281701378 (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r387))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701376 a2281701378 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2281701376 a2281701384 ((0,1),false) (by decide +kernel) (by decide +kernel) r247)
  · exact Or.inl (branch_weaken a2281701376 a2281701408 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701408 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2281701504 ((0,3),false) (by decide +kernel) (by decide +kernel) r220)
  · exact Or.inl (branch_weaken a2281701376 a2281701888 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701888 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2281701376 a2281703424 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2281701384 a2281703424 (by decide +kernel) (by decide +kernel) r247))
  · exact Or.inl (branch_weaken a2281701376 a2281709568 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709568 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2281734144 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2281701504 a2281734144 (by decide +kernel) (by decide +kernel) r220))
  · exact Or.inl (branch_weaken a2281701376 a2281832448 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2281701376 a2282225664 ((2,1),false) (by decide +kernel) (by decide +kernel) r161)
  · exact Or.inl (branch_weaken a2281701376 a2283798528 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798528 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2290089984 ((2,3),false) (by decide +kernel) (by decide +kernel) r164)
  · exact Or.inl (branch_weaken a2281701376 a140024750112 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2281701376 a2281701376 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701376 a11425415682 ((3,2),false) (by decide +kernel) (by decide +kernel) r387)
  · exact Or.inl (branch_weaken a2281701376 a2281701376 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701376 a10871635968 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635968 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2281701376 a36641439744 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36641439744) (by decide +kernel) (transport p5_34012 p4_1302 a522 a36641439744 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a2281701376 a139720654848 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654848 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a552037515264 ((4,3),false) (by decide +kernel) (by decide +kernel) r148)

#print axioms r399

end RUPResearch.KernelDominance7
