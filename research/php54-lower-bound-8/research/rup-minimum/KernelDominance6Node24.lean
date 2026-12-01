import KernelDominance6Node23

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a549755944992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,3),false)}

def a549755944994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,3),false)}

def a549755945000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,3),false)}

def a549755945504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((4,3),false)}

def a549755947040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((4,3),false)}

def a549755953184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((4,3),false)}

def a549755977760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((4,3),false)}

def a551903428640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,3),false)}

def a584115683360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,1),false),((4,3),false)}

theorem r384 : RobS (insert first (PHP 5 4)) 2 (↑a549755944992 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755944992 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755944992 a549755944994 (by decide +kernel) (cube_mono a549755944994 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755944992 a549755944994 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944994 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944992 a549755945000 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945000 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944992 a549755944992 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944992 a549755945120 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945120 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755944992 a549755945504 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945504 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755944992 a549755947040 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755953160 a549755947040 (by decide +kernel) (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a549755944992 a549755953184 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755953184 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755944992 a549755977760 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755977760 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944992 a549755944992 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755944992 a549756469280 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469280 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944992 a549758042144 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042144 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755944992 a549764333600 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333600 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944992 a549789499424 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499424 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755944992 a549890162720 ((3,1),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a549755944992 a550292815904 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292815904 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549755944992 a551903428640 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903428640 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549755944992 a558345879584 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879584 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755944992 a584115683360 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683360 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549755944992 a687194898464 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898464 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a549755944992 a549755944992 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8590459008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false)}

def a8590459016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,0),false)}

def a8590459040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((4,0),false)}

def a8590459520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((4,0),false)}

def a8590461056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((4,0),false)}

def a8590467200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((4,0),false)}

def a8590491776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((4,0),false)}

def a8624013440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,0),false)}

theorem r385 : RobS (insert first (PHP 5 4)) 2 (↑a8590459008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590459008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590459008 a8590459010 (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) r142))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590459008 a8590459010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590459008 a8590459016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459016 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590459008 a8590459040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459040 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a8590459520 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459520 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590459008 a8590461056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590461056 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590459008 a8590467200 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8590491680 a8590467200 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a8590459008 a8590491776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590491776 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590590080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590080 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a8592556160 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556160 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a8590459008 a8598847616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847616 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a8590459008 a8624013440 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013440 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590459008 a8724676736 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676736 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590459008 a9127329920 ((3,2),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a8590459008 a10737942656 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942656 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a8590459008 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459008 a42950197376 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197376 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590459008 a146029412480 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412480 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590459008 a558346272896 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272896 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34359869568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,1),false)}

def a34359869570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,1),false)}

def a34359869600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((4,1),false)}

def a34359870080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((4,1),false)}

def a34359871616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((4,1),false)}

def a34359877760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((4,1),false)}

def a34359902336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((4,1),false)}

def a34494087296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,1),false)}

theorem r386 : RobS (insert first (PHP 5 4)) 2 (↑a34359869568 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359869568 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359869568 a34359869570 (by decide +kernel) (cube_mono a34359869570 a34494613670 (by decide +kernel) r188))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359869568 a34359869570 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869570 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869568 a34359869576 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869576 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359869568 a34359869600 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869600 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869568 a34359869568 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359869568 a34359870080 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359870080 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359869568 a34359871616 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359871616 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869568 a34359877760 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359902240 a34359877760 (by decide +kernel) (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a34359869568 a34359902336 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359902336 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359869568 a34359869568 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359869568 a34360393856 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360393856 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869568 a34361966720 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966720 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a34359869568 a34368258176 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258176 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a34359869568 a34393424000 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393424000 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359869568 a34494087296 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494087296 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869568 a34896740480 ((3,2),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a34359869568 a36507353216 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507353216 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359869568 a42949804160 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804160 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359869568 a34359869568 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359869568 a171798823040 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798823040 a725883159170 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a34359869568 a584115683456 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683456 a725883159170 (by decide +kernel) r132))

def a8590458912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,0),false)}

def a8590458920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,0),false)}

def a8590459424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((4,0),false)}

def a8590460960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((4,0),false)}

def a8590467104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((4,0),false)}

def a8624013344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,0),false)}

theorem r387 : RobS (insert first (PHP 5 4)) 2 (↑a8590458912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590458912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590458912 a8590458914 (by decide +kernel) (cube_mono a8590458914 a43084417190 (by decide +kernel) r142))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590458912 a8590458914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458914 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590458912 a8590458920 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458920 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590458912 a8590458912 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458912 a8590459040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459040 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590458912 a8590459424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459424 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590458912 a8590460960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590460960 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590458912 a8590467104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590467104 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8590458912 a8590491680 ((1,3),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a8590458912 a8590589984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589984 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590458912 a8590458912 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458912 a8592556064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556064 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a8590458912 a8598847520 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847520 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a8590458912 a8624013344 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013344 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590458912 a8724676640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676640 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590458912 a9127329824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329824 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8590458912 a10737942560 ((3,3),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a8590458912 a8590458912 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590458912 a42950197280 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197280 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8590458912 a146029412384 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412384 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590458912 a558346272800 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272800 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34359869472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,1),false)}

def a34359869474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,1),false)}

def a34359869984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((4,1),false)}

def a34359871520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((4,1),false)}

def a34359877664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((4,1),false)}

def a34494087200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,1),false)}

theorem r388 : RobS (insert first (PHP 5 4)) 2 (↑a34359869472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359869472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359869472 a34359869474 (by decide +kernel) (cube_mono a34359869474 a34494613670 (by decide +kernel) r188))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359869472 a34359869474 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869474 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869472 a34359869480 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869480 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359869472 a34359869472 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359869472 a34359869600 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869600 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869472 a34359869984 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359869984 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359869472 a34359871520 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359871520 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869472 a34359877664 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359877664 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34359869472 a34359902240 ((1,3),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a34359869472 a34359869472 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359869472 a34360393760 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360393760 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869472 a34361966624 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966624 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a34359869472 a34368258080 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258080 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a34359869472 a34393423904 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393423904 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359869472 a34494087200 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494087200 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34359869472 a34896740384 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896740384 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34359869472 a36507353120 ((3,3),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a34359869472 a42949804064 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804064 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34359869472 a34359869472 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359869472 a171798822944 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798822944 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a34359869472 a584115683360 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115683360 a725883159074 (by decide +kernel) r137))

def a136315008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false)}

def a136315010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,1),false)}

def a136315040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,1),false)}

def a136315520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((3,1),false)}

def a136317056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((3,1),false)}

def a136323200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((3,1),false)}

def a136347776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((3,1),false)}

def a136446080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,1),false)}

def a169869440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,1),false)}

theorem r389 : RobS (insert first (PHP 5 4)) 2 (↑a136315008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a136315008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a136315008 a136315010 (by decide +kernel) (cube_mono a136315010 a138112147610 (by decide +kernel) r146))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a136315008 a136315010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315010 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136315008 a136315016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315016 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136315008 a136315040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315040 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136315008 a136315008 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136315008 a136315520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a136347650 a136315520 (by decide +kernel) (by decide +kernel) r171))
  · exact Or.inl (branch_weaken a136315008 a136317056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136317056 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136315008 a136323200 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136323200 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136315008 a136347776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a136347776 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a136446080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a136446080 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a136315008 a136839296 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839296 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136315008 a136315008 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136315008 a144703616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703616 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a136315008 a169869440 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869440 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a136315008 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a136315008 a673185920 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185920 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136315008 a2283798656 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798656 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a136315008 a8726249600 ((4,0),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a136315008 a34496053376 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496053376 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a136315008 a137575268480 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268480 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a136315008 a549892128896 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128896 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a537395328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false)}

def a537395330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,2),false)}

def a537395336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,2),false)}

def a537395840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,2),false)}

def a537397376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,2),false)}

def a537403520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,2),false)}

def a537428096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,2),false)}

def a537526400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,2),false)}

def a570949760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,2),false)}

theorem r390 : RobS (insert first (PHP 5 4)) 2 (↑a537395328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a537395328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537395328 a537395330 (by decide +kernel) (cube_mono a537395330 a137978454170 (by decide +kernel) r161))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537395328 a537395330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395330 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395328 a537395336 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395336 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395328 a537395360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395360 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a537395328 a537395328 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395328 a537395840 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537427970 a537395840 (by decide +kernel) (by decide +kernel) r172))
  · exact Or.inl (branch_weaken a537395328 a537397376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397376 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a537395328 a537403520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537403520 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395328 a537428096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a537428096 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537395328 a537526400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526400 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a537395328 a537395328 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395328 a539492480 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492480 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395328 a545783936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783936 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a537395328 a570949760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949760 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a537395328 a671613056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671613056 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a537395328 a537395328 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537395328 a2684878976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878976 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a537395328 a9127329920 ((4,0),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a537395328 a34897133696 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897133696 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a537395328 a137976348800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348800 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a537395328 a550293209216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209216 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a35651712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false)}

def a35651720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,0),false)}

def a35651744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,0),false)}

def a35652224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((3,0),false)}

def a35653760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((3,0),false)}

def a35659904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((3,0),false)}

def a35684480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((3,0),false)}

def a36176000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,0),false)}

theorem r391 : RobS (insert first (PHP 5 4)) 2 (↑a35651712 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35651712 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35651712 a35651714 (by decide +kernel) (cube_mono a35651714 a138011484314 (by decide +kernel) r149))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35651712 a35651714 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651714 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651712 a35651720 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651720 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651712 a35651744 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651744 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35651712 a35651712 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651712 a35652224 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35652224 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35651712 a35653760 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35684360 a35653760 (by decide +kernel) (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a35651712 a35659904 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35659904 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651712 a35684480 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35684480 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651712 a35782784 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782784 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35651712 a36176000 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36176000 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a35651712 a35651712 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651712 a44040320 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040320 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a35651712 a35651712 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35651712 a169869440 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869440 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651712 a572522624 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522624 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651712 a2183135360 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135360 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a35651712 a8625586304 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586304 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a35651712 a34395390080 ((4,1),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a35651712 a137474605184 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605184 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a35651712 a549791465600 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465600 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34078848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false)}

def a34078856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,0),false)}

def a34078880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,0),false)}

def a34079360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,0),false)}

def a34080896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,0),false)}

def a34087040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,0),false)}

def a34111616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,0),false)}

theorem r392 : RobS (insert first (PHP 5 4)) 2 (↑a34078848 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34078848 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34078848 a34078850 (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) r150))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34078848 a34078850 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078848 a34078856 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078856 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34078848 a34078880 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078880 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a34079360 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34079360 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34078848 a34080896 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34080896 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078848 a34087040 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34111520 a34087040 (by decide +kernel) (by decide +kernel) r165))
  · exact Or.inl (branch_weaken a34078848 a34111616 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34111616 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34078848 a34209920 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34209920 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a36176000 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36176000 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a34078848 a42467456 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467456 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a34078848 a34078848 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34078848 a168296576 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296576 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078848 a570949760 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949760 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a34078848 a2181562496 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562496 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a34078848 a8624013440 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013440 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a34078848 a34393817216 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817216 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34078848 a137473032320 ((4,2),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a34078848 a549789892736 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892736 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a537002112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false)}

def a537002114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,2),false)}

def a537002120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,2),false)}

def a537002624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,2),false)}

def a537004160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,2),false)}

def a537010304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,2),false)}

def a537034880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,2),false)}

def a671219840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,2),false)}

theorem r393 : RobS (insert first (PHP 5 4)) 2 (↑a537002112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a537002112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a537002112 a537002114 (by decide +kernel) (cube_mono a537002114 a137978060954 (by decide +kernel) r164))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a537002112 a537002114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002114 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537002112 a537002120 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002120 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537002112 a537002144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002144 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a537002112 a537002112 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537002112 a537002624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002624 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a537002112 a537004160 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a537034760 a537004160 (by decide +kernel) (by decide +kernel) r169))
  · exact Or.inl (branch_weaken a537002112 a537010304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a537010304 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537002112 a537034880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a537034880 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a537002112 a537002112 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537002112 a537526400 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537526400 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a537002112 a539099264 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099264 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537002112 a545390720 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390720 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a537002112 a570556544 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556544 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a537002112 a671219840 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219840 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a537002112 a537002112 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a537002112 a2684485760 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485760 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a537002112 a9126936704 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936704 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a537002112 a34896740480 ((4,1),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a537002112 a137975955584 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955584 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a537002112 a550292816000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292816000 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134348928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false)}

def a134348930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,1),false)}

def a134348960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,1),false)}

def a134349440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,1),false)}

def a134350976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,1),false)}

def a134357120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,1),false)}

def a134381696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,1),false)}

theorem r394 : RobS (insert first (PHP 5 4)) 2 (↑a134348928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134348928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134348928 a134348930 (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) r188))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134348928 a134348930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348930 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348928 a134348936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348936 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134348928 a134348960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348960 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a134349440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134349440 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134348928 a134350976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134350976 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348928 a134357120 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134381600 a134357120 (by decide +kernel) (by decide +kernel) r167))
  · exact Or.inl (branch_weaken a134348928 a134381696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381696 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a134873216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134873216 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348928 a136446080 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136446080 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a134348928 a142737536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737536 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a134348928 a167903360 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903360 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134348928 a134348928 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134348928 a671219840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219840 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a134348928 a2281832576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832576 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a134348928 a8724283520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283520 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134348928 a34494087296 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494087296 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a134348928 a137573302400 ((4,2),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a134348928 a549890162816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137447342088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,2),false)}

def a137447342090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,2),false)}

def a137447342216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,2),false)}

def a137447342600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((4,2),false)}

def a137447344136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447350280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((4,2),false)}

def a137447374856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((4,2),false)}

def a137447473160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,2),false)}

def a137447866376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,2),false)}

def a137984213000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,2),false)}

def a146037276680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false),((4,2),false)}

theorem r395 : RobS (insert first (PHP 5 4)) 2 (↑a137447342088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137447342088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447342088 a137447342090 (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447342088 a137447342090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a137447342120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342120 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137447342088 a137447342216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342216 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137447342088 a137447342600 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137447344130 a137447342600 (by decide +kernel) (by decide +kernel) r173))
  · exact Or.inl (branch_weaken a137447342088 a137447344136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447344136 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137447342088 a137447350280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350280 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137447342088 a137447374856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374856 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137447342088 a137447473160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473160 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a137447342088 a137447866376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866376 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a137447342088 a137449439240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439240 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a137480896520 ((3,0),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a137447342088 a137581559816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559816 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137447342088 a137984213000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984213000 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137447342088 a139594825736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825736 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137447342088 a146037276680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276680 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a171807080456 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080456 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342088 a137447342088 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342088 a687203155976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155976 a689350672490 (by decide +kernel) r113))

def a137447342082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,2),false)}

def a137447342210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,2),false)}

def a137447342594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((4,2),false)}

def a137447350274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((4,2),false)}

def a137447374850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((4,2),false)}

def a137447473154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,2),false)}

def a137447866370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((4,2),false)}

def a137984212994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,2),false)}

def a171807080450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,1),false),((4,2),false)}

theorem r396 : RobS (insert first (PHP 5 4)) 2 (↑a137447342082 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137447342082 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447342082 a137447342090 (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447342082 a137447342082 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342082 a137447342090 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342090 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137447342082 a137447342114 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342114 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137447342082 a137447342210 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342210 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137447342082 a137447342594 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342594 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137447342082 a137447344130 ((1,1),false) (by decide +kernel) (by decide +kernel) r173)
  · exact Or.inl (branch_weaken a137447342082 a137447350274 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447350274 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137447342082 a137447374850 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447374850 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137447342082 a137447473154 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473154 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a137447342082 a137447866370 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866370 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a137447342082 a137449439234 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439234 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137447342082 a137447342082 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342082 a137480896514 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896514 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137447342082 a137581559810 ((3,1),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a137447342082 a137984212994 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212994 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137447342082 a139594825730 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594825730 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137447342082 a146037276674 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276674 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342082 a171807080450 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080450 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137447342082 a137447342082 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447342082 a687203155970 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203155970 a689350672490 (by decide +kernel) r113))

def a8598323208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((4,0),false)}

def a8598323336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,0),false)}

def a8598323720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((4,0),false)}

def a8598325256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((4,0),false)}

def a8598355976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((4,0),false)}

def a8598847496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,0),false)}

def a8600420360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,0),false)}

def a8631877640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,0),false)}

theorem r397 : RobS (insert first (PHP 5 4)) 2 (↑a8598323208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8598323208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598323208 a8598323210 (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598323208 a8598323210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a8598323240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323240 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8598323208 a8598323336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323336 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598323208 a8598323720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323720 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598323208 a8598325256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598325256 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8598323208 a8598331400 ((1,2),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a8598323208 a8598355976 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598355976 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8598323208 a8598454280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454280 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598323208 a8598847496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847496 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a8598323208 a8600420360 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420360 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a8631877640 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877640 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598323208 a8732540936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732540936 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8598323208 a9135194120 ((3,2),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a8598323208 a10745806856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806856 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8598323208 a8598323208 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323208 a42958061576 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061576 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598323208 a146037276680 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276680 a457422438536 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438536) (by decide +kernel) (transport p5_40123 p4_1023 a551911719530 a457422438536 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598323208 a558354137096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137096 a560501653610 (by decide +kernel) r115))

def a34368126978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,1),false)}

def a34368127106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,1),false)}

def a34368127490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((4,1),false)}

def a34368129026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false)}

def a34368159746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((4,1),false)}

def a34368258050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,1),false)}

def a34370224130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((4,1),false)}

def a34502344706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r398 : RobS (insert first (PHP 5 4)) 2 (↑a34368126978 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34368126978 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34368126978 a34368126986 (by decide +kernel) (cube_mono a34368126986 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34368126978 a34368126978 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368126978 a34368126986 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368126986 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34368126978 a34368127010 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127010 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34368126978 a34368127106 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127106 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368126978 a34368127490 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127490 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34368126978 a34368129026 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368129026 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368126978 a34368135170 ((1,2),false) (by decide +kernel) (by decide +kernel) r124)
  · exact Or.inl (branch_weaken a34368126978 a34368159746 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368159746 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34368126978 a34368258050 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258050 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a34368126978 a34368651266 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651266 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368126978 a34370224130 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224130 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a34368126978 a34368126978 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368126978 a34401681410 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401681410 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34368126978 a34502344706 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502344706 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368126978 a34904997890 ((3,2),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a34368126978 a36515610626 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515610626 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34368126978 a42958061570 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061570 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34368126978 a34368126978 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368126978 a171807080450 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080450 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34368126978 a584123940866 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123940866 a586271457386 (by decide +kernel) r114))

def a142606368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false)}

def a142606370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,1),false)}

def a142606496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,1),false)}

def a142606880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((3,1),false)}

def a142608416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((3,1),false)}

def a142614560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((3,1),false)}

def a142639136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((3,1),false)}

def a142737440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,1),false)}

def a176160800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,1),false)}

theorem r399 : RobS (insert first (PHP 5 4)) 2 (↑a142606368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a142606368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a142606368 a142606370 (by decide +kernel) (cube_mono a142606370 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a142606368 a142606370 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606370 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a142606368 a142606376 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606376 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a142606368 a142606368 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606368 a142606496 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606496 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a142606368 a142606880 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a142614530 a142606880 (by decide +kernel) (by decide +kernel) r174))
  · exact Or.inl (branch_weaken a142606368 a142608416 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608416 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a142606368 a142614560 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a142614560 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a142606368 a142639136 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639136 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a142606368 a142737440 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737440 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a142606368 a143130656 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130656 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a142606368 a144703520 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703520 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a142606368 a142606368 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606368 a176160800 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160800 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a142606368 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a142606368 a679477280 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477280 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a142606368 a2290090016 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090016 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a142606368 a8732540960 ((4,0),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a142606368 a34502344736 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502344736 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a142606368 a137581559840 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559840 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a142606368 a549898420256 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420256 a552045936746 (by decide +kernel) r117))

#print axioms r399

end RUPResearch.KernelDominance6
