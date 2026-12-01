import KernelDominance7Node15

namespace RUPResearch.KernelDominance7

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

def a169869314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,1),false)}

def a34527510530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606725634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923586050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r256 : RobS (insert first (PHP 5 4)) 2 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772162 a167772170 (by decide +kernel) r19)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772162 a167772162 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772170 ((0,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a167772162 a167772194 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772194 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167772290 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167772674 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772674 a8768782850 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a167772162 a167774210 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774210 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167780354 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780354 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167804930 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167903234 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a167772162 a168296450 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a169869314 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869314 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a176160770 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160770 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a551542620290 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772162 a140024750114 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772162 a8757706754 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a167772162 a34527510530 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34527510530) (by decide +kernel) (transport p5_30412 p4_0123 a524810 a34527510530 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a167772162 a137606725634 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725634 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a549923586050 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a570425376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false)}

def a570425384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((3,2),false)}

def a570425504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((3,2),false)}

def a570425888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,0),false),((3,2),false)}

def a570427424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,0),false),((3,2),false)}

def a570433568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,0),false),((3,2),false)}

def a570458144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,2),false)}

def a570949664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,2),false)}

def a578813984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,2),false)}

def a34930163744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,1),false)}

def a550326239264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,3),false)}

theorem r257 : RobS (insert first (PHP 5 4)) 2 (↑a570425376 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a570425376 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570425376 a570425378 (by decide +kernel) r20)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570425376 a570425378 ((0,0),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a570425376 a570425384 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425384 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570425376 a570425376 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425376 a570425504 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425504 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570425376 a570425888 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425888 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a570425376 a570427424 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427424 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a570425376 a570433568 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433568 a138019479584 (by decide +kernel) r82))
  · exact Or.inl (branch_weaken a570425376 a570458144 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458144 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a570425376 a570556448 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556448 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570425376 a570949664 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949664 a37145282600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425376 a572522528 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522528 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a570425376 a578813984 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813984 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425376 a570425376 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425376 a551542620320 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570425376 a570425376 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425376 a37145282600 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282600) (by decide +kernel) (transport p5_30124 p4_2031 a551911719530 a37145282600 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570425376 a9160359968 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359968 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a570425376 a34930163744 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34930163744) (by decide +kernel) (transport p5_30412 p4_2013 a2097674 a34930163744 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a570425376 a138009378848 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378848 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a570425376 a550326239264 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239264 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a570425346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false)}

def a570425354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,2),false)}

def a570425474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,2),false)}

def a570425858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false),((3,2),false)}

def a570427394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,2),false)}

def a570433538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,2),false)}

def a570458114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,2),false)}

def a570949634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,2),false)}

def a578813954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,2),false)}

def a34930163714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,1),false)}

def a550326239234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,3),false)}

theorem r258 : RobS (insert first (PHP 5 4)) 2 (↑a570425346 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a570425346 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570425346 a570425354 (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570425346 a570425346 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425346 a570425354 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a570425346 a570425378 ((0,2),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a570425346 a570425474 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425474 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a570425346 a570425858 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425858 a9171436034 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a570425346 a570427394 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427394 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425346 a570433538 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433538 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a570425346 a570458114 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458114 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425346 a570556418 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556418 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a570425346 a570949634 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949634 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425346 a572522498 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522498 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a570425346 a578813954 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813954 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425346 a570425346 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425346 a551542620290 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570425346 a570425346 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425346 a37145282570 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570425346 a9160359938 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359938 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r119)))
  · exact Or.inl (branch_weaken a570425346 a34930163714 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34930163714) (by decide +kernel) (transport p5_30412 p4_0213 a2097674 a34930163714 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a570425346 a138009378818 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378818 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a570425346 a550326239234 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239234 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a536871072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false)}

def a536871584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((3,2),false)}

def a536873120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((3,2),false)}

def a536879264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,2),false)}

def a536903840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,2),false)}

def a537002144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,2),false)}

def a537395360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,2),false)}

def a538968224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,2),false)}

def a545259680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,2),false)}

def a34896609440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((4,1),false)}

theorem r259 : RobS (insert first (PHP 5 4)) 2 (↑a536871072 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536871072 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536871072 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536871072 a35031353510 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a536871072 a9160491689 ((0,1),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a536871072 a536871072 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871072 a536871072 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871072 a536871584 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871584 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a536871072 a536873120 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873120 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a536871072 a536879264 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879264 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a536871072 a536903840 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903840 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a536871072 a537002144 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002144 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a536871072 a537395360 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395360 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536871072 a538968224 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968224 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a536871072 a545259680 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259680 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536871072 a570425504 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425504 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a536871072 a671088800 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088800 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536871072 a536871072 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871072 a2684354720 ((3,3),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a536871072 a9126805664 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805664 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a536871072 a34896609440 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896609440) (by decide +kernel) (transport p5_03412 p4_2310 a2097674 a34896609440 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a536871072 a137975824544 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824544 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a536871072 a550292684960 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684960 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a33554562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false)}

def a33555074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,0),false)}

def a33556610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,0),false)}

def a33562754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,0),false)}

def a33587330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,0),false)}

def a33685634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,0),false)}

def a34078850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false)}

def a35651714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,0),false)}

def a41943170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,0),false)}

def a34393292930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,1),false)}

theorem r260 : RobS (insert first (PHP 5 4)) 2 (↑a33554562 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554562 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554562 a138011484314 (by decide +kernel) r118)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554562 a33554562 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a138011484314 ((0,1),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a33554562 a34528037030 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a33554562 a33554562 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a33555074 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a33554562 a33556610 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556610 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a33562754 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562754 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554562 a33587330 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a33685634 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685634 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a33554562 a34078850 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a35651714 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651714 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554562 a41943170 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943170 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a33554562 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a167772290 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a570425474 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425474 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554562 a2181038210 ((3,3),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a33554562 a8623489154 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489154 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a33554562 a34393292930 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393292930) (by decide +kernel) (transport p5_03412 p4_0312 a2097674 a34393292930 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a33554562 a137472508034 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554562 a549789368450 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368450 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a536870952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false)}

def a536871464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((3,2),false)}

def a536873000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,2),false)}

def a536879144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,2),false)}

def a536903720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,2),false)}

def a537002024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,2),false)}

def a537395240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,2),false)}

def a538968104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,2),false)}

def a545259560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,2),false)}

def a9126805544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,0),false)}

def a34896609320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,1),false)}

def a550292684840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,3),false)}

theorem r261 : RobS (insert first (PHP 5 4)) 2 (↑a536870952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536870952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870952 a586808328298 (by decide +kernel) r96)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870952 a586808328298 ((0,0),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a536870952 a536870952 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870952 a536870952 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870952 a9160491689 ((0,3),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a536870952 a536871464 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871464 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a536870952 a536873000 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873000 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a536870952 a536879144 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879144 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a536870952 a536903720 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903720 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536870952 a537002024 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002024 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a536870952 a537395240 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395240 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a536870952 a538968104 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968104 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a536870952 a545259560 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259560 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536870952 a570425384 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425384 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a536870952 a671088680 ((3,1),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a536870952 a536870952 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870952 a2684354600 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354600 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536870952 a9126805544 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805544 a9160491689 (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a536870952 a34896609320 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896609320) (by decide +kernel) (transport p5_04312 p4_1203 a524810 a34896609320 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a536870952 a137975824424 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824424 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a536870952 a550292684840 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684840 a586808328298 (by decide +kernel) r96))

def a33554442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false)}

def a33554954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,0),false)}

def a33556490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,0),false)}

def a33562634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false)}

def a33587210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,0),false)}

def a33685514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,0),false)}

def a34078730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,0),false)}

def a35651594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false)}

def a41943050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,0),false)}

def a34393292810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,1),false)}

def a137472507914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,2),false)}

def a549789368330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,3),false)}

theorem r262 : RobS (insert first (PHP 5 4)) 2 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554442 a551945273450 (by decide +kernel) r95)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a551945273450 ((0,2),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a33554442 a138011484314 ((0,3),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a33554442 a33554954 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a33554442 a33556490 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a33562634 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554442 a33587210 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33554442 a33685514 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a33554442 a34078730 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a35651594 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554442 a41943050 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33554442 a33554442 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a167772170 ((3,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a33554442 a570425354 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554442 a2181038090 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038090 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33554442 a8623489034 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a33554442 a34393292810 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393292810) (by decide +kernel) (transport p5_03412 p4_0123 a524810 a34393292810 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a33554442 a137472507914 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554442 a549789368330 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) r95))

def a536870946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false)}

def a536871458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,2),false)}

def a536872994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,2),false)}

def a536879138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,2),false)}

def a536903714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,2),false)}

def a537002018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,2),false)}

def a537395234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,2),false)}

def a538968098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,2),false)}

def a545259554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,2),false)}

def a34896609314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,1),false)}

def a550292684834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,3),false)}

theorem r263 : RobS (insert first (PHP 5 4)) 2 (↑a536870946 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536870946 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870946 a586808328298 (by decide +kernel) r96)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870946 a536870946 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870946 a586808328298 ((0,1),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a536870946 a536870946 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870946 a35031353510 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a536870946 a536871458 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871458 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536870946 a536872994 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872994 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536870946 a536879138 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879138 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a536870946 a536903714 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903714 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536870946 a537002018 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002018 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a536870946 a537395234 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395234 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536870946 a538968098 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968098 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536870946 a545259554 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259554 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536870946 a570425378 ((3,0),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a536870946 a671088674 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088674 a35031353510 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a35031353510) (by decide +kernel) (transport p5_03124 p4_2031 a551911719530 a35031353510 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536870946 a536870946 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870946 a2684354594 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354594 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a536870946 a9126805538 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805538 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536870946 a34896609314 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34896609314) (by decide +kernel) (transport p5_03412 p4_2013 a2097674 a34896609314 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a536870946 a137975824418 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824418 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a536870946 a550292684834 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684834 a586808328298 (by decide +kernel) r96))

def a33554466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false)}

def a33554978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,0),false)}

def a33556514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,0),false)}

def a33562658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,0),false)}

def a33587234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,0),false)}

def a33685538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,0),false)}

def a34078754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,0),false)}

def a35651618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,0),false)}

def a41943074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,0),false)}

def a34393292834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,1),false)}

def a549789368354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,3),false)}

theorem r264 : RobS (insert first (PHP 5 4)) 2 (↑a33554466 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554466 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554466 a551945273450 (by decide +kernel) r95)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554466 a33554466 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554466 a551945273450 ((0,1),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a33554466 a33554466 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554466 a34528037030 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a33554466 a33554978 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554978 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a33554466 a33556514 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556514 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a33562658 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562658 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a33587234 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587234 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33554466 a33685538 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685538 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a33554466 a34078754 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078754 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a35651618 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651618 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a41943074 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943074 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33554466 a33554466 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554466 a167772194 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772194 a34528037030 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34528037030) (by decide +kernel) (transport p5_03124 p4_0231 a551911719530 a34528037030 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a570425378 ((3,2),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a33554466 a2181038114 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038114 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a33554466 a8623489058 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489058 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a33554466 a34393292834 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34393292834) (by decide +kernel) (transport p5_03412 p4_0213 a2097674 a34393292834 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a33554466 a137472507938 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507938 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a549789368354 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368354 a551945273450 (by decide +kernel) r95))

def a550292684808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,3),false)}

def a550292684810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,3),false)}

def a550292685320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false),((4,3),false)}

def a550292686856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false),((4,3),false)}

def a550292693000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((4,3),false)}

def a550292717576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,3),false)}

def a550294781960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301073416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326239240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a558882619400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652423176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a661963939880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r265 : RobS (insert first (PHP 5 4)) 2 (↑a550292684808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550292684808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292684808 a550292684810 (by decide +kernel) (cube_mono a550292684810 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292684808 a550292684810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684810 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684808 a550292684840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684840 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684808 a550292684936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684936 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a550292684808 a550292685320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550292686850 a550292685320 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a550292684808 a550292686856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292686856 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292693000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292693000 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a550292684808 a550292717576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717576 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684808 a550292815880 ((2,0),false) (by decide +kernel) (by decide +kernel) r32)
  · exact Or.inl (branch_weaken a550292684808 a550293209096 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209096 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550294781960 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781960 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a550292684808 a550301073416 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073416 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684808 a550326239240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239240 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550426902536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902536 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684808 a552440168456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168456 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684808 a558882619400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619400 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684808 a584652423176 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584652423176) (by decide +kernel) (transport p5_40312 p4_1320 a2097674 a584652423176 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a550292684808 a687731638280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638280 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a550292684808 a550292684808 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789368328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,3),false)}

def a549789368360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((4,3),false)}

def a549789368840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((4,3),false)}

def a549789370376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((4,3),false)}

def a549789401096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,3),false)}

def a549789499400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((4,3),false)}

def a549797756936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,3),false)}

def a584149106696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false),((4,3),false)}

def a687228321800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,2),false),((4,3),false)}

def a725883159050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r266 : RobS (insert first (PHP 5 4)) 2 (↑a549789368328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549789368328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789368328 a549789368330 (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789368328 a549789368330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368328 a549789368360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368360 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368328 a549789368456 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368456 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549789368328 a549789368840 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368840 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549789368328 a549789370376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789370376 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549789376520 ((1,2),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a549789368328 a549789401096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401096 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368328 a549789499400 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499400 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549789368328 a549789892616 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892616 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549791465480 ((2,2),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a549789368328 a549797756936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756936 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368328 a549923586056 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586056 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a550326239240 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239240 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a551936851976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851976 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368328 a558379302920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302920 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549789368328 a584149106696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584149106696) (by decide +kernel) (transport p5_40312 p4_1302 a2097674 a584149106696 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549789368328 a687228321800 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321800 a725883159050 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159050) (by decide +kernel) (transport p5_40123 p4_1230 a551911719530 a725883159050 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368328 a549789368328 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549890031648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,3),false)}

def a549890031650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,3),false)}

def a549890032160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,1),false),((4,3),false)}

def a549890033696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,1),false),((4,3),false)}

def a549890039840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,1),false),((4,3),false)}

def a549890064416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,3),false)}

def a549890555936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((4,3),false)}

def a549898420256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,3),false)}

def a549923586080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a558479966240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,0),false),((4,3),false)}

def a584249770016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,1),false),((4,3),false)}

theorem r267 : RobS (insert first (PHP 5 4)) 2 (↑a549890031648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890031648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890031648 a549890031650 (by decide +kernel) (cube_mono a549890031650 a552045936746 (by decide +kernel) r94))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890031648 a549890031650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031650 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031648 a549890031656 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031656 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031648 a549890031648 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031648 a549890031776 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031776 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549890032160 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549890039810 a549890032160 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a549890031648 a549890033696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033696 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549890039840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890039840 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549890064416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064416 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031648 a549890162720 ((2,0),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a549890031648 a549890555936 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555936 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549892128800 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549892128800 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549898420256 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420256 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031648 a549923586080 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586080 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a549890031648 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031648 a550426902560 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902560 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031648 a552037515296 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515296 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031648 a558479966240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966240 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a549890031648 a584249770016 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584249770016) (by decide +kernel) (transport p5_43012 p4_1320 a2097674 a584249770016 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890031648 a687328985120 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985120 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a549890031648 a549890031648 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549890031618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,3),false)}

def a549890032130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false),((4,3),false)}

def a549890033666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,3),false)}

def a549890064386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,3),false)}

def a549890555906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a549898420226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a550426902530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a584249769986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a687328985090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r268 : RobS (insert first (PHP 5 4)) 2 (↑a549890031618 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890031618 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890031618 a549890031626 (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) r94))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031618 a549890031626 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031618 a549890031650 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031650 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031618 a549890031746 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031746 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890032130 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890032130 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549890031618 a549890033666 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890039810 ((1,2),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a549890031618 a549890064386 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064386 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031618 a549890162690 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a549890031618 a549890555906 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555906 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549892128770 ((2,2),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a549890031618 a549898420226 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420226 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031618 a549923586050 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031618 a550426902530 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902530 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a552037515266 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515266 a552045936746 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549890031618 a558479966210 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966210 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a549890031618 a584249769986 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584249769986) (by decide +kernel) (transport p5_43012 p4_1302 a2097674 a584249769986 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549890031618 a687328985090 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985090 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789368352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,3),false)}

def a549789368864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,0),false),((4,3),false)}

def a549789370400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,0),false),((4,3),false)}

def a549789376544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,0),false),((4,3),false)}

def a549789401120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((4,3),false)}

def a549789499424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((4,3),false)}

def a549797756960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a584149106720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,1),false),((4,3),false)}

theorem r269 : RobS (insert first (PHP 5 4)) 2 (↑a549789368352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549789368352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789368352 a549789368354 (by decide +kernel) (cube_mono a549789368354 a551945273450 (by decide +kernel) r95))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789368352 a549789368354 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368354 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368352 a549789368360 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368360 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368352 a549789368352 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368352 a549789368480 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368480 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549789368352 a549789368864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368864 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549789368352 a549789370400 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549789376520 a549789370400 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a549789368352 a549789376544 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789376544 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a549789401120 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401120 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368352 a549789499424 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499424 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549789368352 a549789892640 ((2,1),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a549789368352 a549791465504 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791465504 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a549797756960 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756960 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368352 a549789368352 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368352 a549923586080 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586080 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a550326239264 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239264 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a551936852000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852000 a551945273450 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a549789368352 a558379302944 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302944 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549789368352 a584149106720 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584149106720) (by decide +kernel) (transport p5_43012 p4_1302 a8396810 a584149106720 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a549789368352 a687228321824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321824 a725883159074 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159074) (by decide +kernel) (transport p5_40123 p4_2130 a551911719530 a725883159074 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789368352 a549789368352 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a550292684802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,3),false)}

def a550292685314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false),((4,3),false)}

def a550292692994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,2),false),((4,3),false)}

def a550292717570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,3),false)}

def a550294781954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301073410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,3),false)}

def a584652423170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,1),false),((4,3),false)}

theorem r270 : RobS (insert first (PHP 5 4)) 2 (↑a550292684802 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550292684802 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292684802 a550292684810 (by decide +kernel) (cube_mono a550292684810 a586808328298 (by decide +kernel) r96))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292684802 a550292684802 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684802 a550292684810 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684810 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684802 a550292684834 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684834 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684802 a550292684930 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684930 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a550292684802 a550292685314 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292685314 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a550292684802 a550292686850 ((1,1),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a550292684802 a550292692994 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292692994 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a550292684802 a550292717570 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717570 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684802 a550292815874 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292815874 a561181229570 (by decide +kernel) r72))
  · exact Or.inl (branch_weaken a550292684802 a550293209090 ((2,1),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a550292684802 a550294781954 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781954 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a550292684802 a550301073410 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073410 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684802 a550326239234 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239234 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684802 a550426902530 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902530 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684802 a550292684802 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684802 a552440168450 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168450 a586808328298 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a550292684802 a558882619394 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619394 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684802 a584652423170 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584652423170) (by decide +kernel) (transport p5_40312 p4_1302 a8396810 a584652423170 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a550292684802 a687731638274 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638274 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a550292684802 a550292684802 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8724152352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,0),false)}

def a8724152864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,1),false),((4,0),false)}

def a8724154400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,1),false),((4,0),false)}

def a8724160544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,1),false),((4,0),false)}

def a8724283424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,0),false)}

def a8724676640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((4,0),false)}

def a43083890720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,0),false),((4,1),false)}

theorem r271 : RobS (insert first (PHP 5 4)) 2 (↑a8724152352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8724152352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8724152352 a8724152354 (by decide +kernel) (cube_mono a8724152354 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8724152352 a8724152354 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152354 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a8724152360 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152360 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8724152352 a8724152352 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152352 a8724152480 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152480 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a8724152864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152864 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8724152352 a8724154400 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724154400 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a8724160544 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724160544 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a8724185120 ((1,3),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a8724152352 a8724283424 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283424 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8724152352 a8724676640 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676640 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a8726249504 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249504 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a8732540960 ((2,3),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a8724152352 a8757706784 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706784 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8724152352 a8724152352 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152352 a9261023264 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023264 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a8724152352 a10871636000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636000 a11425415714 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a8724152352 a8724152352 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152352 a43083890720 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43083890720) (by decide +kernel) (transport p5_43012 p4_1023 a2097674 a43083890720 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8724152352 a146163105824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105824 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a8724152352 a558479966240 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966240 a713099315240 (by decide +kernel) r109))

#print axioms r271

end RUPResearch.KernelDominance7
