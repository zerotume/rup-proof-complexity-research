import KernelDominance6Node24

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a545259528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false)}

def a545259530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,2),false)}

def a545259656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,2),false)}

def a545260040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((3,2),false)}

def a545261576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,2),false)}

def a545267720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,2),false)}

def a545292296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,2),false)}

def a545390600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,2),false)}

def a545783816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,2),false)}

def a578813960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,2),false)}

theorem r400 : RobS (insert first (PHP 5 4)) 2 (↑a545259528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a545259528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545259528 a545259530 (by decide +kernel) (cube_mono a545259530 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545259528 a545259530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259530 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a545259528 a545259528 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259528 a545259560 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259560 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a545259528 a545259656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259656 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a545259528 a545260040 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a545261570 a545260040 (by decide +kernel) (by decide +kernel) r175))
  · exact Or.inl (branch_weaken a545259528 a545261576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545261576 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a545259528 a545267720 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267720 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a545259528 a545292296 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292296 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a545259528 a545390600 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390600 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a545259528 a545783816 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783816 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a545259528 a547356680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356680 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a545259528 a545259528 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259528 a578813960 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813960 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a545259528 a679477256 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477256 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a545259528 a545259528 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259528 a2692743176 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743176 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a545259528 a9135194120 ((4,0),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a545259528 a34904997896 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34904997896 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a545259528 a137984213000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984213000 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a545259528 a550301073416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073416 a552448589930 (by decide +kernel) r116))

def a41943072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false)}

def a41943080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,0),false)}

def a41943200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,0),false)}

def a41943584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((3,0),false)}

def a41945120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((3,0),false)}

def a41951264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((3,0),false)}

def a41975840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((3,0),false)}

def a42467360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,0),false)}

theorem r401 : RobS (insert first (PHP 5 4)) 2 (↑a41943072 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a41943072 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41943072 a41943074 (by decide +kernel) (cube_mono a41943074 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41943072 a41943074 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943074 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a41943072 a41943080 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943080 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a41943072 a41943072 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943072 a41943200 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943200 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a41943072 a41943584 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943584 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a41943072 a41945120 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a41951240 a41945120 (by decide +kernel) (by decide +kernel) r168))
  · exact Or.inl (branch_weaken a41943072 a41951264 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41951264 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a41943072 a41975840 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975840 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a41943072 a42074144 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074144 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a41943072 a42467360 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467360 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a41943072 a44040224 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040224 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a41943072 a41943072 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943072 a41943072 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943072 a176160800 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160800 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943072 a578813984 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813984 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943072 a2189426720 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426720 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a41943072 a8631877664 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877664 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a41943072 a34401681440 ((4,1),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a41943072 a137480896544 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896544 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a41943072 a549797756960 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756960 a551945273450 (by decide +kernel) r118))

def a41943048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false)}

def a41943176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,0),false)}

def a41943560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((3,0),false)}

def a41945096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,0),false)}

def a41975816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,0),false)}

def a42467336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,0),false)}

def a44040200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,0),false)}

theorem r402 : RobS (insert first (PHP 5 4)) 2 (↑a41943048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a41943048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a41943048 a41943050 (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a41943048 a41943050 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a41943048 a41943048 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a41943080 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943080 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a41943048 a41943176 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943176 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a41943048 a41943560 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943560 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a41943048 a41945096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a41945096 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a41943048 a41951240 ((1,2),false) (by decide +kernel) (by decide +kernel) r168)
  · exact Or.inl (branch_weaken a41943048 a41975816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41975816 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a41943048 a42074120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074120 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a41943048 a42467336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467336 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a41943048 a44040200 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040200 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a41943048 a41943048 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a41943048 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a41943048 a176160776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160776 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943048 a578813960 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813960 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a41943048 a2189426696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426696 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a41943048 a8631877640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877640 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a41943048 a34401681416 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401681416 a34538391560 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a41943048 a137480896520 ((4,2),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a41943048 a549797756936 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756936 a551945273450 (by decide +kernel) r118))

def a545259522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false)}

def a545259650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,2),false)}

def a545260034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((3,2),false)}

def a545267714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,2),false)}

def a545292290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,2),false)}

def a545390594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,2),false)}

def a545783810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,2),false)}

def a679477250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,2),false)}

theorem r403 : RobS (insert first (PHP 5 4)) 2 (↑a545259522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a545259522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a545259522 a545259530 (by decide +kernel) (cube_mono a545259530 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a545259522 a545259522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259522 a545259530 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259530 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a545259522 a545259554 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259554 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a545259522 a545259650 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259650 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a545259522 a545260034 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545260034 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a545259522 a545261570 ((1,1),false) (by decide +kernel) (by decide +kernel) r175)
  · exact Or.inl (branch_weaken a545259522 a545267714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545267714 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a545259522 a545292290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545292290 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a545259522 a545390594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390594 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a545259522 a545783810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783810 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a545259522 a547356674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356674 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a545259522 a545259522 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259522 a578813954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813954 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a545259522 a679477250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477250 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a545259522 a545259522 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a545259522 a2692743170 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743170 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a545259522 a9135194114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194114 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a545259522 a34904997890 ((4,1),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a545259522 a137984212994 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212994 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a545259522 a550301073410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073410 a552448589930 (by decide +kernel) r116))

def a142606338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false)}

def a142606466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,1),false)}

def a142606850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((3,1),false)}

def a142608386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false)}

def a142639106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,1),false)}

def a142737410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,1),false)}

def a144703490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,1),false)}

theorem r404 : RobS (insert first (PHP 5 4)) 2 (↑a142606338 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a142606338 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142606338 a142606346 (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142606338 a142606338 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a142606346 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a142606338 a142606370 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606370 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a142606338 a142606466 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606466 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a142606338 a142606850 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606850 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a142606338 a142608386 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608386 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a142606338 a142614530 ((1,2),false) (by decide +kernel) (by decide +kernel) r174)
  · exact Or.inl (branch_weaken a142606338 a142639106 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639106 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a142606338 a142737410 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737410 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a142606338 a143130626 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130626 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a142606338 a144703490 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703490 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a142606338 a142606338 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a176160770 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160770 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a142606338 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606338 a679477250 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477250 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606338 a2290089986 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290089986 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a142606338 a8732540930 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540930 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a142606338 a34502344706 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502344706 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a142606338 a137581559810 ((4,2),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a142606338 a549898420226 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420226 a552045936746 (by decide +kernel) r117))

def a2148007968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false)}

def a2148007970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,3),false)}

def a2148007976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,3),false)}

def a2148008480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((3,3),false)}

def a2148010016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((3,3),false)}

def a2148016160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((3,3),false)}

def a2148040736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,3),false)}

def a2148139040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,3),false)}

def a2181562400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,3),false)}

theorem r405 : RobS (insert first (PHP 5 4)) 2 (↑a2148007968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2148007968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2148007968 a2148007970 (by decide +kernel) (cube_mono a2148007970 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2148007968 a2148007970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007970 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2148007968 a2148007976 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007976 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2148007968 a2148007968 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007968 a2148008096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148008096 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2148007968 a2148008480 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2148016130 a2148008480 (by decide +kernel) (by decide +kernel) r176))
  · exact Or.inl (branch_weaken a2148007968 a2148010016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148010016 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2148007968 a2148016160 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148016160 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2148007968 a2148040736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148040736 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2148007968 a2148139040 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139040 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007968 a2148007968 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007968 a2150105120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105120 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2148007968 a2156396576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396576 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a2148007968 a2181562400 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562400 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2148007968 a2282225696 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225696 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2148007968 a2684878880 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878880 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a2148007968 a2148007968 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2148007968 a10737942560 ((4,0),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a2148007968 a36507746336 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507746336 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2148007968 a139586961440 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961440 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2148007968 a551903821856 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821856 a551912243306 (by decide +kernel) r160))

def a2147614752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false)}

def a2147614754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,3),false)}

def a2147614760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,3),false)}

def a2147615264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((3,3),false)}

def a2147616800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((3,3),false)}

def a2147622944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((3,3),false)}

def a2147647520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,3),false)}

def a2281832480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,3),false)}

theorem r406 : RobS (insert first (PHP 5 4)) 2 (↑a2147614752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2147614752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147614752 a2147614754 (by decide +kernel) (cube_mono a2147614754 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147614752 a2147614754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614754 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2147614752 a2147614760 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614760 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2147614752 a2147614752 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614752 a2147614880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614880 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147614752 a2147615264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147615264 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147614752 a2147616800 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147622920 a2147616800 (by decide +kernel) (by decide +kernel) r170))
  · exact Or.inl (branch_weaken a2147614752 a2147622944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147622944 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2147614752 a2147647520 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147647520 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2147614752 a2147614752 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614752 a2148139040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139040 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614752 a2149711904 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711904 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2147614752 a2156003360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003360 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a2147614752 a2181169184 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169184 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147614752 a2281832480 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832480 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a2147614752 a2684485664 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485664 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a2147614752 a2147614752 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147614752 a10737549344 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737549344 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2147614752 a36507353120 ((4,1),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a2147614752 a139586568224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568224 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a2147614752 a551903428640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428640 a551911850090 (by decide +kernel) r163))

def a8912904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false)}

def a8912906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((2,3),false)}

def a8912936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,3),false)}

def a8913416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false),((2,3),false)}

def a8914952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,3),false)}

def a8921096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,3),false)}

def a8945672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,3),false)}

theorem r407 : RobS (insert first (PHP 5 4)) 2 (↑a8912904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8912904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8912904 a8912906 (by decide +kernel) (cube_mono a8912906 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8912904 a8912906 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912906 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a8912904 a8912904 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912904 a8912936 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912936 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a8912904 a8913032 ((0,3),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a8912904 a8913416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913416 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a8912904 a8914952 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8914952 a37153671176 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a8912904 a8921096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921096 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a8912904 a8945672 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945672 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a8912904 a137985925160 ((2,0),false) (by decide +kernel) (by decide +kernel) r159)
  · exact Or.inl (branch_weaken a8912904 a8912904 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912904 a8634565130 ((2,2),false) (by decide +kernel) (by decide +kernel) r184)
  · exact Or.inl (branch_weaken a8912904 a8912904 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8912904 a42467336 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467336 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a8912904 a143130632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130632 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a8912904 a545783816 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783816 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a8912904 a2156396552 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396552 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a8912904 a8598847496 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847496 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a8912904 a34368651272 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651272 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a8912904 a137447866376 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866376 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a8912904 a549764726792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726792 a551912243306 (by decide +kernel) r160))

def a8519682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false)}

def a8519690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,3),false)}

def a8519714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,3),false)}

def a8520194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false)}

def a8527874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,3),false)}

theorem r408 : RobS (insert first (PHP 5 4)) 2 (↑a8519682 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8519682 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519682 a8519690 (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519682 a8519682 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a8519690 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519690 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a8519682 a8519714 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519714 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a8519682 a8519810 ((0,3),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a8519682 a8520194 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8520194 a11433804290 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a8519682 a8521730 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521730 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a8519682 a8527874 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8527874 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a8519682 a8552450 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552450 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a8519682 a8519682 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a137985925154 ((2,1),false) (by decide +kernel) (by decide +kernel) r162)
  · exact Or.inl (branch_weaken a8519682 a34504837130 ((2,2),false) (by decide +kernel) (by decide +kernel) r183)
  · exact Or.inl (branch_weaken a8519682 a8519682 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519682 a42074114 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074114 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8519682 a142737410 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737410 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a8519682 a545390594 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390594 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a8519682 a2156003330 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003330 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a8519682 a8598454274 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454274 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8519682 a34368258050 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258050 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a8519682 a137447473154 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473154 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a8519682 a549764333570 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333570 a551911850090 (by decide +kernel) r163))

def a2621448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false)}

def a2621450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((2,2),false)}

def a2621576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,2),false)}

def a2621960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,1),false),((2,2),false)}

def a2623496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false)}

def a2629640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,1),false),((2,2),false)}

def a2654216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((2,2),false)}

def a36175880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,0),false)}

def a2150105096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,3),false)}

def a8592556040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,0),false)}

def a549758435336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,3),false)}

theorem r409 : RobS (insert first (PHP 5 4)) 2 (↑a2621448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2621448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621448 a2621450 (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) r161))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621448 a2621450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621450 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a2621448 a2621448 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a2621480 ((0,2),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a2621448 a2621576 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621576 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a2621448 a2621960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621960 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a2621448 a2623496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623496 a37147379720 (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a2621448 a2629640 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2629640 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a2621448 a2654216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654216 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a2621448 a551910277256 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2621448 a2621448 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a2621448 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621448 a8634565130 ((2,3),false) (by decide +kernel) (by decide +kernel) r184)
  · exact Or.inl (branch_weaken a2621448 a36175880 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175880 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a2621448 a136839176 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839176 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a2621448 a539492360 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492360 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a2621448 a2150105096 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105096 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621448 a8592556040 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556040 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a2621448 a34362359816 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362359816 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a2621448 a137441574920 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574920 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a2621448 a549758435336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435336 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a655368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false)}

def a655400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((2,1),false)}

def a655496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((2,1),false)}

def a655880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((2,1),false)}

def a657416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false)}

def a663560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((2,1),false)}

def a688136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,1),false)}

def a537526280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,2),false)}

def a2148139016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,3),false)}

def a137439608840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,2),false)}

def a549756469256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,3),false)}

theorem r410 : RobS (insert first (PHP 5 4)) 2 (↑a655368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a655368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655368 a655370 (by decide +kernel) r59)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655368 a655370 ((0,0),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a655368 a655368 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a655400 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a655400 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a655368 a655496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a655496 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a655368 a655880 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a655880 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a655368 a657416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a657416 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a655368 a663560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a663560 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a655368 a688136 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a688136 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a655368 a655368 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a655368 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655368 a551910277256 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a655368 a137985925160 ((2,3),false) (by decide +kernel) (by decide +kernel) r159)
  · exact Or.inl (branch_weaken a655368 a34209800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209800 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a655368 a134873096 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873096 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a655368 a537526280 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526280 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a655368 a2148139016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148139016 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a655368 a8590589960 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589960 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a655368 a34360393736 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360393736 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a655368 a137439608840 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608840 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a655368 a549756469256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469256 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549757911048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,3),false)}

def a549757911050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,3),false)}

def a549757911080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,3),false)}

def a549757911560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((4,3),false)}

def a549757913096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757919240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757943816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758042120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,3),false)}

def a551905394696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,3),false)}

def a558347845640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,3),false)}

theorem r411 : RobS (insert first (PHP 5 4)) 2 (↑a549757911048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549757911048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757911048 a549757911050 (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757911048 a549757911050 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911048 a549757911080 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911080 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911048 a549757911176 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911176 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549757911048 a549757911560 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549757913090 a549757911560 (by decide +kernel) (by decide +kernel) r177))
  · exact Or.inl (branch_weaken a549757911048 a549757913096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757913096 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549757911048 a549757919240 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919240 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549757911048 a549757943816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943816 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911048 a549758042120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042120 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549758435336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435336 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911048 a549766299656 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299656 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911048 a549791465480 ((3,0),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a549757911048 a549892128776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128776 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549757911048 a550294781960 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781960 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549757911048 a551905394696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394696 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911048 a558347845640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845640 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a584117649416 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649416 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911048 a687196864520 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864520 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549757911048 a549757911048 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549757911042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,3),false)}

def a549757911074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,3),false)}

def a549757911554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((4,3),false)}

def a549757919234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757943810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758042114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((4,3),false)}

def a549758435330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((4,3),false)}

def a551905394690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,3),false)}

def a584117649410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,1),false),((4,3),false)}

theorem r412 : RobS (insert first (PHP 5 4)) 2 (↑a549757911042 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549757911042 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757911042 a549757911050 (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757911042 a549757911042 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911042 a549757911050 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911050 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911042 a549757911074 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911074 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911042 a549757911170 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911170 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549757911042 a549757911554 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911554 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549757911042 a549757913090 ((1,1),false) (by decide +kernel) (by decide +kernel) r177)
  · exact Or.inl (branch_weaken a549757911042 a549757919234 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757919234 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549757911042 a549757943810 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757943810 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911042 a549758042114 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042114 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911042 a549758435330 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435330 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911042 a549757911042 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757911042 a549766299650 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299650 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911042 a549791465474 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465474 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549757911042 a549892128770 ((3,1),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a549757911042 a550294781954 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781954 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549757911042 a551905394690 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551905394690 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549757911042 a558347845634 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845634 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911042 a584117649410 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649410 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549757911042 a687196864514 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864514 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549757911042 a549757911042 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8592031752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false)}

def a8592031784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,0),false)}

def a8592032264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((4,0),false)}

def a8592033800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((4,0),false)}

def a8592039944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((4,0),false)}

def a8625586184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,0),false)}

theorem r413 : RobS (insert first (PHP 5 4)) 2 (↑a8592031752 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8592031752 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592031752 a8592031754 (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) r131))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592031752 a8592031754 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a8592031784 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031784 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592031752 a8592031880 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031880 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031752 a8592032264 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592032264 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592031752 a8592033800 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033800 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8592031752 a8592039944 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592039944 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031752 a8592064520 ((1,3),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a8592031752 a8592162824 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162824 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592031752 a8592556040 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556040 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a8600420360 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420360 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a8592031752 a8625586184 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586184 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592031752 a8726249480 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249480 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8592031752 a9128902664 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902664 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031752 a10739515400 ((3,3),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a8592031752 a8592031752 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031752 a42951770120 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770120 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031752 a146030985224 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985224 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031752 a558347845640 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845640 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34361835522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,1),false)}

def a34361835554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,1),false)}

def a34361836034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((4,1),false)}

def a34361837570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false)}

def a34361843714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((4,1),false)}

def a34361966594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((4,1),false)}

def a34496053250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,1),false)}

theorem r414 : RobS (insert first (PHP 5 4)) 2 (↑a34361835522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34361835522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34361835522 a34361835530 (by decide +kernel) (cube_mono a34361835530 a172337668250 (by decide +kernel) r130))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34361835522 a34361835522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361835522 a34361835530 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835530 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835522 a34361835554 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835554 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34361835522 a34361835650 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835650 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835522 a34361836034 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361836034 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34361835522 a34361837570 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361837570 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34361835522 a34361843714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361843714 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835522 a34361868290 ((1,3),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a34361835522 a34361966594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966594 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a34361835522 a34362359810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362359810 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34361835522 a34361835522 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361835522 a34370224130 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224130 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a34361835522 a34395389954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395389954 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34361835522 a34496053250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496053250 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34361835522 a34898706434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898706434 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835522 a36509319170 ((3,3),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a34361835522 a42951770114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770114 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34361835522 a34361835522 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361835522 a171800788994 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800788994 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835522 a584117649410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649410 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2228226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false)}

def a2228234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,2),false)}

def a2228354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,2),false)}

def a2228738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false)}

def a2230274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false)}

def a2236418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,0),false),((2,2),false)}

def a2260994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,2),false)}

def a136445954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,1),false)}

def a2149711874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,3),false)}

theorem r415 : RobS (insert first (PHP 5 4)) 2 (↑a2228226 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2228226 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2228226 a2228234 (by decide +kernel) (cube_mono a2228234 a137978060954 (by decide +kernel) r164))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2228226 a2228226 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228226 a2228234 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228234 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a2228226 a2228258 ((0,2),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a2228226 a2228354 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228354 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a2228226 a2228738 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228738 a11427512834 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2228226 a2230274 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a2228226 a2236418 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2236418 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a2228226 a2260994 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2260994 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228226 a2228226 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228226 a551910277250 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2228226 a2228226 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228226 a34504837130 ((2,3),false) (by decide +kernel) (by decide +kernel) r183)
  · exact Or.inl (branch_weaken a2228226 a35782658 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782658 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a2228226 a136445954 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445954 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a2228226 a539099138 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099138 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a2228226 a2149711874 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711874 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228226 a8592162818 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162818 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a2228226 a34361966594 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966594 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a2228226 a137441181698 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181698 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a2228226 a549758042114 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042114 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r415

end RUPResearch.KernelDominance6
