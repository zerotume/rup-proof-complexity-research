import KernelDominance3Node1

namespace RUPResearch.KernelDominance3

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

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

def a34527510530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a34528037030 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606725634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a140024750114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a549923586050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r32 : RobS (insert first (PHP 5 4)) 2 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772162 a167772170 (by decide +kernel) r2)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772162 a167772162 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772170 ((0,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a167772162 a167772194 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772194 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167772290 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167772674 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772674 a8768782850 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8757838505 a8768782850 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a167772162 a167774210 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774210 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167780354 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780354 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167804930 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a167772162 a167903234 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a167772162 a168296450 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03214 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a169869314 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869314 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30214 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a176160770 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160770 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a551542620290 ((3,2),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a167772162 a140024750114 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772162 a8757706754 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a167772162 a34527510530 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34527510530) (by decide +kernel) (transport p5_30412 p4_0123 a524810 a34527510530 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a167772162 a137606725634 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137606725634) (by decide +kernel) (transport p5_30412 p4_0123 a2097674 a137606725634 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a167772162 a549923586050 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) r15))

def a550292684808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,3),false)}

def a550292684810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,3),false)}

def a550292684840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,3),false)}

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

theorem r33 : RobS (insert first (PHP 5 4)) 2 (↑a550292684808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550292684808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292684808 a550292684810 (by decide +kernel) (cube_mono a550292684810 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292684808 a550292684810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684810 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684808 a550292684840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684840 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292684936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684936 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292685320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550292686850 a550292685320 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a550292684808 a550292686856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292686856 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292693000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292693000 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04123 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292717576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717576 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03124 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292815880 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a550292686850 a550292815880 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a550292684808 a550293209096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209096 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34021 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550294781960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781960 a687733743770 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687733743770) (by decide +kernel) (transport p5_04213 p4_3012 a551911719530 a687733743770 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550301073416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073416 a552448589930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552448589930) (by decide +kernel) (transport p5_03214 p4_2013 a551911719530 a552448589930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550326239240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239240 a551542620296 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a550292684808 a550426902536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902536 a551542620296 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684808 a552440168456 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552440168456) (by decide +kernel) (transport p5_34012 p4_3210 a2097674 a552440168456 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a550292684808 a558882619400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619400 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a584652423176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584652423176) (by decide +kernel) (transport p5_40312 p4_1320 a2097674 a584652423176 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a550292684808 a687731638280 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687731638280) (by decide +kernel) (transport p5_43012 p4_2310 a2097674 a687731638280 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789368328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,3),false)}

def a549789368330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,3),false)}

def a549789368360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((4,3),false)}

def a549789368840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((4,3),false)}

def a549789370376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((4,3),false)}

def a549789401096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,3),false)}

def a549789499400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((4,3),false)}

def a549789892616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((4,3),false)}

def a549791465480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549797756936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,3),false)}

def a551936851976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945273450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a584149106696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false),((4,3),false)}

def a687228321800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r34 : RobS (insert first (PHP 5 4)) 2 (↑a549789368328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549789368328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789368328 a549789368330 (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789368328 a549789368330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368328 a549789368360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368360 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549789368456 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368456 a558379434665 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a549789368328 a549789368840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368840 a558379434665 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a549789368328 a549789370376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789370376 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549789376520 ((1,2),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a549789368328 a549789401096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401096 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549789499400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499400 a558379434665 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a549789368328 a549789892616 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892616 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34021 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549791465480 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a549789376520 a549791465480 (by decide +kernel) (by decide +kernel) r8))
  · exact Or.inl (branch_weaken a549789368328 a549797756936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756936 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03214 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368328 a549923586056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586056 a551542620296 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a549789368328 a550326239240 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239240 a551542620296 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a549789368328 a551936851976 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551936851976) (by decide +kernel) (transport p5_34012 p4_3012 a2097674 a551936851976 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549789368328 a558379302920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302920 a558379434665 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a549789368328 a584149106696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584149106696) (by decide +kernel) (transport p5_40312 p4_1302 a2097674 a584149106696 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549789368328 a687228321800 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687228321800) (by decide +kernel) (transport p5_43012 p4_2301 a8396810 a687228321800 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549890031618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,3),false)}

def a549890031626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,3),false)}

def a549890031650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,3),false)}

def a549890032130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false),((4,3),false)}

def a549890033666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,3),false)}

def a549890039810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890064386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,3),false)}

def a549890162690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890555906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a549892128770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549898420226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a550426902530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a552037515266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045936746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a561181229570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a584249769986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a687328985090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r35 : RobS (insert first (PHP 5 4)) 2 (↑a549890031618 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890031618 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890031618 a549890031626 (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031618 a549890031626 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890031650 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031650 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890031746 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031746 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890032130 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890032130 a561181229570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a561181229570) (by decide +kernel) (transport p5_34012 p4_3120 a551911719530 a561181229570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890033666 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890039810 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a550292686850 a549890039810 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a549890031618 a549890064386 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064386 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890162690 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a561181229570) (by decide +kernel) (transport p5_34021 p4_3120 a551911719530 a561181229570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890555906 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555906 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04213 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549892128770 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a550292686850 a549892128770 (by decide +kernel) (by decide +kernel) r9))
  · exact Or.inl (branch_weaken a549890031618 a549898420226 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420226 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03214 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549923586050 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031618 a550426902530 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902530 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a549890031618 a552037515266 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552037515266) (by decide +kernel) (transport p5_34012 p4_3102 a2097674 a552037515266 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890031618 a558479966210 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966210 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a584249769986 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584249769986) (by decide +kernel) (transport p5_43012 p4_1302 a2097674 a584249769986 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890031618 a687328985090 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a687328985090) (by decide +kernel) (transport p5_40312 p4_2301 a8396810 a687328985090 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a9126805512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false)}

def a9126805544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,0),false)}

def a9126805640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((4,0),false)}

def a9126806024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false),((4,0),false)}

def a9126807560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false),((4,0),false)}

def a9126813704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((4,0),false)}

def a9126936584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,0),false)}

def a9127329800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false),((4,0),false)}

def a9128902664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,0),false)}

def a9135194120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9160359944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9160491689 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a11274289160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a43486543880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45735217160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a146565758984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,2),false)}

theorem r36 : RobS (insert first (PHP 5 4)) 2 (↑a9126805512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9126805512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9126805512 a9126805514 (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9126805512 a9126805514 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a9126805544 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805544 a9160491689 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8757838505 a9160491689 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a9126805512 a9126805640 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805640 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9126806024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126806024 a9160491689 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8757838505 a9160491689 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a9126805512 a9126807560 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807560 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34012 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9126813704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813704 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04123 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9126838280 ((1,3),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a9126805512 a9126936584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936584 a9160491689 (by decide +kernel) (learned_transport p5_02134 p4_0213 first a8757838505 a9160491689 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a9126805512 a9127329800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329800 a45735217160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a45735217160) (by decide +kernel) (transport p5_34021 p4_0231 a551911719530 a45735217160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9128902664 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902664 a146567864474 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146567864474) (by decide +kernel) (transport p5_04213 p4_0132 a551911719530 a146567864474 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9135194120 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a9126838280 a9135194120 (by decide +kernel) (by decide +kernel) r7))
  · exact Or.inl (branch_weaken a9126805512 a9160359944 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359944 a9160491689 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8757838505 a9160491689 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a9126805512 a9261023240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023240 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a11274289160 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a11274289160) (by decide +kernel) (transport p5_34012 p4_2301 a8396810 a11274289160 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a43486543880 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43486543880) (by decide +kernel) (transport p5_40312 p4_1023 a2097674 a43486543880 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a9126805512 a146565758984 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146565758984) (by decide +kernel) (transport p5_43012 p4_2013 a2097674 a146565758984 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a9126805512 a558882619400 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619400 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

theorem r37 : RobS (insert first (PHP 5 4)) 2 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217768 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217768 a552045936746 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a8757838505 ((0,3),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a134217768 a134218280 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218280 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134219816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134225960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225960 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134250536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250536 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134348840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348840 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a134742056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522920) (by decide +kernel) (transport p5_10234 p4_2031 a551911719530 a34494522920 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a136314920 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314920 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a142606376 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606376 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03214 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a167772200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a134217768 a134217768 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a671088680 ((3,2),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a134217768 a2281701416 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2281701416) (by decide +kernel) (transport p5_03124 p4_1230 a8714 a2281701416 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a134217768 a8724152360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152360 a8757838505 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a134217768 a34493956136 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493956136) (by decide +kernel) (transport p5_03412 p4_1203 a131594 a34493956136 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134217768 a137573171240 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137573171240) (by decide +kernel) (transport p5_03412 p4_1203 a524810 a137573171240 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a134217768 a549890031656 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031656 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134217864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false)}

def a134218376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,1),false)}

def a134219912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,1),false)}

def a134226056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,1),false)}

def a134250632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,1),false)}

def a134348936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false)}

def a134742152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,1),false)}

def a136315016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,1),false)}

def a142606472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,1),false)}

def a2281701512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false)}

def a34493956232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,1),false)}

def a34494523016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137573171336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,2),false)}

theorem r38 : RobS (insert first (PHP 5 4)) 2 (↑a134217864 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217864 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217864 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217864 a138112147610 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134217864 a134217864 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a8757838505 ((0,2),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a134217864 a134217864 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a134218376 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218376 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134219912 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219912 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134226056 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226056 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134250632 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134348936 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348936 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a134742152 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742152 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a136315016 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315016 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a142606472 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606472 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a167772296 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a134217864 a134217864 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a671088776 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088776 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a2281701512 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2281701512) (by decide +kernel) (transport p5_03124 p4_1302 a2570 a2281701512 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a134217864 a8724152456 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152456 a8757838505 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a134217864 a34493956232 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493956232) (by decide +kernel) (transport p5_03412 p4_1302 a131594 a34493956232 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134217864 a137573171336 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137573171336) (by decide +kernel) (transport p5_03412 p4_1320 a2097674 a137573171336 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a134217864 a549890031752 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031752 a551542620296 (by decide +kernel) r14))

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

def a34493956106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,1),false)}

def a34494522890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34504837130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a137573171210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,2),false)}

theorem r39 : RobS (insert first (PHP 5 4)) 2 (↑a134217738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217738 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217738 a134217738 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a134217738 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a552045936746 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134217738 a138112147610 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a134217738 a134218250 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a134219786 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a134225930 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225930 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a134250506 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a134348810 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348810 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a134742026 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742026 a34494522890 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494522890) (by decide +kernel) (transport p5_10234 p4_0231 a551911719530 a34494522890 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a136314890 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314890 a34504837130 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837130) (by decide +kernel) (transport p5_20134 p4_0231 a551911719530 a34504837130 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a142606346 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03214 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a167772170 ((3,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a134217738 a134217738 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a671088650 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138112147610) (by decide +kernel) (transport p5_03124 p4_1032 a551911719530 a138112147610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a2281701386 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2281701386) (by decide +kernel) (transport p5_03124 p4_1032 a8714 a2281701386 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a134217738 a8724152330 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a34493956106 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34493956106) (by decide +kernel) (transport p5_03412 p4_1023 a131594 a34493956106 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a134217738 a137573171210 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137573171210) (by decide +kernel) (transport p5_03412 p4_1023 a2097674 a137573171210 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a134217738 a549890031626 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a34393292810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,1),false)}

def a37145282570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a137472507914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,2),false)}

def a138011484314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

theorem r40 : RobS (insert first (PHP 5 4)) 2 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554442 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a551945273450 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a33554442 a138011484314 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a33554442 a33554954 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623622825 a8634565130 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33554442 a33556490 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a33562634 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a33587210 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a33685514 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33554442 a34078730 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30214 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a35651594 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03214 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a41943050 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03214 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a33554442 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a167772170 ((3,1),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a33554442 a570425354 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a2181038090 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2181038090) (by decide +kernel) (transport p5_03124 p4_0132 a8714 a2181038090 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a33554442 a8623489034 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a33554442 a34393292810 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393292810) (by decide +kernel) (transport p5_03412 p4_0123 a524810 a34393292810 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a33554442 a137472507914 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137472507914) (by decide +kernel) (transport p5_03412 p4_0123 a2097674 a137472507914 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a33554442 a549789368330 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a33554562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false)}

def a33555074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,0),false)}

def a33556610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,0),false)}

def a33562754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,0),false)}

def a33587330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,0),false)}

def a33685634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,0),false)}

def a34078850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false)}

def a35651714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,0),false)}

def a41943170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,0),false)}

def a570425474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,2),false)}

def a2181038210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false)}

def a34393292930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,1),false)}

def a137472508034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,2),false)}

theorem r41 : RobS (insert first (PHP 5 4)) 2 (↑a33554562 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554562 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554562 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554562 a33554562 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a138011484314 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a33554562 a34528037030 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a33554562 a33554562 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a33555074 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623653545 a8634565250 (by decide +kernel) (by decide +kernel) r19)))
  · exact Or.inl (branch_weaken a33554562 a33556610 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556610 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a33562754 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562754 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a33587330 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a33554562 a33685634 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685634 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r19)))
  · exact Or.inl (branch_weaken a33554562 a34078850 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03214 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a35651714 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651714 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03214 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a41943170 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943170 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a33554562 a33554562 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a167772290 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a570425474 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425474 a138011484314 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a138011484314) (by decide +kernel) (transport p5_03124 p4_0132 a551911719530 a138011484314 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a2181038210 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2181038210) (by decide +kernel) (transport p5_03124 p4_0312 a2570 a2181038210 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a33554562 a8623489154 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489154 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r19)))
  · exact Or.inl (branch_weaken a33554562 a34393292930 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393292930) (by decide +kernel) (transport p5_03412 p4_0312 a2097674 a34393292930 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a33554562 a137472508034 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137472508034) (by decide +kernel) (transport p5_03412 p4_0321 a2097674 a137472508034 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a33554562 a549789368450 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368450 a551542620290 (by decide +kernel) r15))

def a537395714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false)}

def a8589967368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false)}

def a8589967400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((4,0),false)}

def a8589967496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,0),false)}

def a8589967880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((4,0),false)}

def a8589969416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((4,0),false)}

def a8589975560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((4,0),false)}

def a8590098440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,0),false)}

def a8590491656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((4,0),false)}

def a8592064520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,0),false)}

def a8598355976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((4,0),false)}

def a8623521800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,0),false)}

def a8724185096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((4,0),false)}

def a10737451016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,3),false),((4,0),false)}

def a42949705736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,1),false)}

def a43084457480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a146028920840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,2),false)}

def a558345781256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,0),false),((4,3),false)}

theorem r42 : RobS (insert first (PHP 5 4)) 2 (↑a8589967368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589967368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589967368 a8589967370 (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589967368 a8589967370 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a8589967400 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967400 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8589967496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a8589967368 a8589967880 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967880 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8589969416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589969416 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8589967368 a8589975560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589975560 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a8590098440 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590098440 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8589967368 a8590491656 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491656 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8592064520 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8598331400 a8592064520 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a8589967368 a8598355976 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355976 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a8623521800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521800 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r20)))
  · exact Or.inl (branch_weaken a8589967368 a8724185096 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185096 a43084457480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084457480) (by decide +kernel) (transport p5_14023 p4_0231 a551911719530 a43084457480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589967368 a9126838280 ((3,2),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a8589967368 a10737451016 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a10737451016) (by decide +kernel) (transport p5_13402 p4_3012 a537395714 a10737451016 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8589967368 a8589967368 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589967368 a42949705736 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949705736) (by decide +kernel) (transport p5_40123 p4_1032 a2097674 a42949705736 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8589967368 a146028920840 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a146028920840) (by decide +kernel) (transport p5_40123 p4_0213 a8396810 a146028920840 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a8589967368 a558345781256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781256 a560501653610 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a560501653610) (by decide +kernel) (transport p5_04123 p4_0123 a551911719530 a560501653610 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a32904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false)}

def a33416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,3),false)}

def a41096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((1,3),false)}

def a163976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false)}

def a557192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,1),false)}

def a2130056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,2),false)}

def a8421512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false)}

def a33587336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,0),false)}

def a536903816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,2),false)}

def a2147516552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,3),false)}

def a34359771272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,1),false)}

def a137438986376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,2),false)}

def a137977962650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r43 : RobS (insert first (PHP 5 4)) 2 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32904 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32904 a137977962650 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32904 a32904 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a8623653545 ((0,2),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a32904 a32904 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a33416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33416 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a34952 ((1,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a32904 a41096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41096 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a32904 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32904 a163976 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163976 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a557192 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557192 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a2130056 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130056 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a8421512 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421512 a551542620296 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a32904 a33587336 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587336 a8623653545 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a32904 a134250632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494523016) (by decide +kernel) (transport p5_10234 p4_3021 a551911719530 a34494523016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a536903816 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903816 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32904 a2147516552 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147516552) (by decide +kernel) (transport p5_01324 p4_3102 a131594 a2147516552 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a32904 a8589967496 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967496 a8623653545 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a32904 a34359771272 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771272) (by decide +kernel) (transport p5_04123 p4_1302 a524810 a34359771272 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a32904 a137438986376 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438986376) (by decide +kernel) (transport p5_01423 p4_3120 a2097674 a137438986376 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32904 a549755846792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a32898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false)}

def a34946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((1,3),false)}

def a41090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((1,3),false)}

def a163970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false)}

def a557186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false)}

def a2130050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,2),false)}

def a8421506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false)}

def a134250626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,1),false)}

def a536903810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,2),false)}

def a2147516546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,3),false)}

def a34359771266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,1),false)}

def a34494515366 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a137438986370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,2),false)}

theorem r44 : RobS (insert first (PHP 5 4)) 2 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32898 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32898 a32898 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a137977962650 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32898 a34494515366 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a32898 a32898 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a33410 ((1,0),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a32898 a34946 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34946 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a41090 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41090 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a32898 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a163970 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163970 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a557186 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557186 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a2130050 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130050 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0213 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a8421506 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421506 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a32898 a33587330 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a551542620290 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a32898 a134250626 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494515366) (by decide +kernel) (transport p5_01234 p4_3021 a551911719530 a34494515366 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a536903810 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903810 a137977962650 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977962650) (by decide +kernel) (transport p5_01234 p4_3012 a551911719530 a137977962650 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a2147516546 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147516546) (by decide +kernel) (transport p5_01324 p4_3012 a131594 a2147516546 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a32898 a8589967490 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a34359771266 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359771266) (by decide +kernel) (transport p5_01423 p4_3012 a2097674 a34359771266 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32898 a137438986370 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438986370) (by decide +kernel) (transport p5_01423 p4_3021 a2097674 a137438986370 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a32898 a549755846786 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false)}

def a2696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false)}

def a10376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,2),false)}

def a133256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false)}

def a526472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false)}

def a2099336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,2),false)}

def a8390792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,3),false)}

def a33556616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,0),false)}

def a536873096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,2),false)}

def a2147485832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,3),false)}

def a8589936776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,0),false)}

def a34359740552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,1),false)}

def a37145282696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a137438955656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,2),false)}

def a137977931930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r45 : RobS (insert first (PHP 5 4)) 2 (↑a2184 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2184 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2184 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2184 a137977931930 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2184 a2184 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a8623622825 ((0,2),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a2184 a2184 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a2696 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2696 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a2184 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2184 a10376 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10376 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a34952 ((1,3),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a2184 a133256 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133256 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a526472 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526472 a37145282696 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282696) (by decide +kernel) (transport p5_30124 p4_3021 a551911719530 a37145282696 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a2099336 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099336 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a8390792 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390792 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a33556616 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556616 a8623622825 (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a2184 a134219912 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219912 a34504837256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837256) (by decide +kernel) (transport p5_20134 p4_3021 a551911719530 a34504837256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a536873096 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873096 a137977931930 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977931930) (by decide +kernel) (transport p5_01234 p4_1032 a551911719530 a137977931930 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2184 a2147485832 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147485832) (by decide +kernel) (transport p5_01324 p4_1302 a524810 a2147485832 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2184 a8589936776 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936776 a8623622825 (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a2184 a34359740552 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740552) (by decide +kernel) (transport p5_01423 p4_1302 a131594 a34359740552 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2184 a137438955656 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438955656) (by decide +kernel) (transport p5_01423 p4_1320 a2097674 a137438955656 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2184 a549755816072 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816072 a551911713416 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713416) (by decide +kernel) (transport p5_10234 p4_1023 a551911719530 a551911713416 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false)}

def a2690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false)}

def a8834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,2),false)}

def a131714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false)}

def a524930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,1),false)}

def a2097794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,2),false)}

def a8389250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,3),false)}

def a134218370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,1),false)}

def a536871554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,2),false)}

def a2147484290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,3),false)}

def a34359739010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,1),false)}

def a34494483110 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a137438954114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,2),false)}

def a137977930394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem r46 : RobS (insert first (PHP 5 4)) 2 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a642 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a642 a642 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a137977930394 ((0,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a642 a34494483110 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a642 a642 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a642 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a2690 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2690 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a8834 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8834 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0213 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a33410 ((1,3),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a642 a131714 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131714 a11425415810 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a11425415810) (by decide +kernel) (transport p5_30124 p4_3120 a551911719530 a11425415810 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a524930 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524930 a34494483110 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a2097794 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097794 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a8389250 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389250 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a33555074 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623653545 a8634565250 (by decide +kernel) (by decide +kernel) r19)))
  · exact Or.inl (branch_weaken a642 a134218370 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218370 a34494483110 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34494483110) (by decide +kernel) (transport p5_01234 p4_0231 a551911719530 a34494483110 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a536871554 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871554 a137977930394 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977930394) (by decide +kernel) (transport p5_01234 p4_0132 a551911719530 a137977930394 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a2147484290 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147484290) (by decide +kernel) (transport p5_01324 p4_0312 a524810 a2147484290 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a642 a8589935234 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8623653545 a8634565250 (by decide +kernel) (by decide +kernel) r19)))
  · exact Or.inl (branch_weaken a642 a34359739010 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359739010) (by decide +kernel) (transport p5_01423 p4_0312 a2097674 a34359739010 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a642 a137438954114 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438954114) (by decide +kernel) (transport p5_01423 p4_0321 a2097674 a137438954114 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a642 a549755814530 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false)}

def a2600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false)}

def a34856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,3),false)}

def a133160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false)}

def a526376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false)}

def a2099240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,2),false)}

def a8390696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,3),false)}

def a33556520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,0),false)}

def a536873000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,2),false)}

def a2147485736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,3),false)}

def a8589936680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,0),false)}

def a34359740456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,1),false)}

def a37145282600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a137438955560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,2),false)}

def a137977961000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a549755815976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,3),false)}

def a551911721066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r47 : RobS (insert first (PHP 5 4)) 2 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2088 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2088 a551911721066 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2088 a2088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a2088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a8623622825 ((0,3),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a2088 a2600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2600 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2088 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2088 a10280 ((1,2),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a2088 a34856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34856 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a133160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133160 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a526376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526376 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2099240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099240 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a8390696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390696 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a33556520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556520 a8623622825 (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a2088 a134219816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34504837160) (by decide +kernel) (transport p5_20134 p4_2031 a551911719530 a34504837160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a536873000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873000 a137977961000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137977961000) (by decide +kernel) (transport p5_10234 p4_1032 a551911719530 a137977961000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2088 a2147485736 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147485736) (by decide +kernel) (transport p5_01324 p4_1230 a2097674 a2147485736 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a2088 a8589936680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936680 a8623622825 (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a2088 a34359740456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359740456) (by decide +kernel) (transport p5_01423 p4_1203 a131594 a34359740456 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a2088 a137438955560 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137438955560) (by decide +kernel) (transport p5_01423 p4_1203 a524810 a137438955560 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a2088 a549755815976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815976 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r47

end RUPResearch.KernelDominance3
