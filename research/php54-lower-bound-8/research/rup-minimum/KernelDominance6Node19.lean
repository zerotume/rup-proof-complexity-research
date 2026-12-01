import KernelDominance6Node18

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2684354688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false)}

def a2684354690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((3,3),false)}

def a2684354696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((3,3),false)}

def a2684355200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,2),false),((3,3),false)}

def a2684356736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,2),false),((3,3),false)}

def a2684362880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,2),false),((3,3),false)}

def a2684387456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,2),false),((3,3),false)}

def a2684485760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((3,3),false)}

def a2684878976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((3,3),false)}

theorem r304 : RobS (insert first (PHP 5 4)) 2 (↑a2684354688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2684354688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2684354688 a2684354690 (by decide +kernel) (cube_mono a2684354690 a140125413530 (by decide +kernel) r135))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2684354688 a2684354690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354690 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2684354688 a2684354696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354696 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2684354688 a2684354720 ((0,2),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a2684354688 a2684354688 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354688 a2684355200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684355200 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a2684354688 a2684356736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356736 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a2684354688 a2684362880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684362880 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a2684354688 a2684387456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684387456 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2684354688 a2684485760 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485760 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2684354688 a2684878976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878976 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a2684354688 a2686451840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451840 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2684354688 a2692743296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2692743296 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a2684354688 a37145282696 ((3,0),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a2684354688 a11425415810 ((3,1),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a2684354688 a2684354688 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354688 a2684354688 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354688 a11274289280 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289280 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2684354688 a37044093056 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044093056 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a2684354688 a140123308160 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308160 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2684354688 a552440168576 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168576 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))

def a2281701504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false)}

def a2281701506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((3,3),false)}

def a2281701536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((3,3),false)}

def a2281702016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false),((3,3),false)}

def a2281703552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false),((3,3),false)}

def a2281709696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false),((3,3),false)}

def a2281734272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false),((3,3),false)}

def a2281832576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,3),false)}

def a2283798656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((3,3),false)}

def a10871636096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a139720654976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a140024750240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r305 : RobS (insert first (PHP 5 4)) 2 (↑a2281701504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2281701504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701504 a2281701506 (by decide +kernel) (cube_mono a2281701506 a36641966246 (by decide +kernel) r144))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701504 a2281701506 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701506 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2281701504 a2281701512 ((0,1),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a2281701504 a2281701536 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701536 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a2281702016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281702016 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a2281701504 a2281703552 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281703552 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a2281701504 a2281709696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709696 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a2281701504 a2281734272 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281734272 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2281832576 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832576 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2281701504 a2282225792 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225792 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2281701504 a2283798656 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798656 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a2290090112 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2290090112 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a2281701504 a140024750240 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a11425415810 ((3,2),false) (by decide +kernel) (by decide +kernel) r134)
  · exact Or.inl (branch_weaken a2281701504 a2281701504 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701504 a10871636096 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636096 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a2281701504 a36641439872 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641439872 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2281701504 a139720654976 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654976 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2281701504 a552037515392 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515392 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))

def a2181038208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false)}

def a2181038216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((3,3),false)}

def a2181038240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((3,3),false)}

def a2181038720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false),((3,3),false)}

def a2181040256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false),((3,3),false)}

def a2181046400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false),((3,3),false)}

def a2181070976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false),((3,3),false)}

def a2181562496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,3),false)}

def a2183135360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,3),false)}

def a36540776576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a139619991680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,2),false)}

theorem r306 : RobS (insert first (PHP 5 4)) 2 (↑a2181038208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2181038208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038208 a2181038210 (by decide +kernel) r26)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038208 a2181038210 ((0,0),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a2181038208 a2181038216 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038216 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181038208 a2181038240 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038240 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a2181038720 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038720 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a2181038208 a2181040256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040256 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a2181038208 a2181046400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046400 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a2181038208 a2181070976 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181070976 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a2181169280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181169280 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181038208 a2181562496 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562496 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a2181038208 a2183135360 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135360 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a2189426816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2189426816 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a140024750240 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2181038208 a37145282696 ((3,2),false) (by decide +kernel) (by decide +kernel) r133)
  · exact Or.inl (branch_weaken a2181038208 a2181038208 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038208 a10770972800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972800 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a2181038208 a36540776576 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776576 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a2181038208 a139619991680 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991680 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2181038208 a551936852096 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852096 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))

def a137573171328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,2),false)}

def a137573171330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,2),false)}

def a137573171336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,2),false)}

def a137573171360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((4,2),false)}

def a137573171840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false),((4,2),false)}

def a137573173376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false),((4,2),false)}

def a137573179520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false),((4,2),false)}

def a137573204096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false),((4,2),false)}

def a137573695616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575268480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,2),false)}

def a137606725760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a146163105920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,2),false)}

theorem r307 : RobS (insert first (PHP 5 4)) 2 (↑a137573171328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573171328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171328 a137573171330 (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) r146))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171328 a137573171330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171328 a137573171336 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171336 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171328 a137573171360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171360 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a137573171840 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573203970 a137573171840 (by decide +kernel) (by decide +kernel) r65))
  · exact Or.inl (branch_weaken a137573171328 a137573173376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173376 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137573171328 a137573179520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179520 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171328 a137573204096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573204096 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573302400 ((2,0),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a137573171328 a137573695616 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695616 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137573171328 a137575268480 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268480 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171328 a137581559936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559936 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137606725760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725760 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a138110042240 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042240 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171328 a139720654976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654976 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a146163105920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105920 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a171932909696 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909696 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a687328985216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985216 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137472508032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,2),false)}

def a137472508034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,2),false)}

def a137472508040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((4,2),false)}

def a137472508064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((4,2),false)}

def a137472508544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false),((4,2),false)}

def a137472510080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false),((4,2),false)}

def a137472516224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false),((4,2),false)}

def a137472540800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472639104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((4,2),false)}

def a137474605184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,2),false)}

def a171832246400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false),((4,2),false)}

theorem r308 : RobS (insert first (PHP 5 4)) 2 (↑a137472508032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137472508032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472508032 a137472508034 (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) r149))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472508032 a137472508034 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472508032 a137472508040 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508040 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472508032 a137472508064 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508064 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a137472508544 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508544 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137472508032 a137472510080 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137472540680 a137472510080 (by decide +kernel) (by decide +kernel) r64))
  · exact Or.inl (branch_weaken a137472508032 a137472516224 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516224 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472508032 a137472540800 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472540800 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472639104 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472639104 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137472508032 a137473032320 ((2,1),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a137472508032 a137474605184 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605184 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472508032 a137480896640 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896640 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a137606725760 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725760 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a138009378944 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378944 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472508032 a139619991680 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991680 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a146062442624 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442624 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137472508032 a171832246400 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246400 a725883159170 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a687228321920 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321920 a725883159170 (by decide +kernel) r132))

def a8724152448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false)}

def a8724152450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,0),false)}

def a8724152456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,0),false)}

def a8724152480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((4,0),false)}

def a8724152960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,1),false),((4,0),false)}

def a8724154496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,1),false),((4,0),false)}

def a8724160640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,1),false),((4,0),false)}

def a8724185216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724283520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,0),false)}

def a8724676736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((4,0),false)}

theorem r309 : RobS (insert first (PHP 5 4)) 2 (↑a8724152448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8724152448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8724152448 a8724152450 (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) r142))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8724152448 a8724152450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152448 a8724152456 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152456 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8724152448 a8724152480 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152480 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a8724152960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152960 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8724152448 a8724154496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724154496 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152448 a8724160640 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8724185120 a8724160640 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a8724152448 a8724185216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185216 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724283520 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283520 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8724152448 a8724676736 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676736 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152448 a8726249600 ((2,2),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a8724152448 a8732541056 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732541056 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8757706880 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706880 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a9261023360 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023360 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8724152448 a10871636096 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636096 a11425415810 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a43083890816 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890816 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152448 a146163105920 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105920 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a558479966336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966336 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34393292928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,1),false)}

def a34393292930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,1),false)}

def a34393292936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((4,1),false)}

def a34393292960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((4,1),false)}

def a34393293440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((3,0),false),((4,1),false)}

def a34393294976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((3,0),false),((4,1),false)}

def a34393301120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((3,0),false),((4,1),false)}

def a34393325696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((3,0),false),((4,1),false)}

def a34393424000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((4,1),false)}

def a34393817216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,1),false)}

theorem r310 : RobS (insert first (PHP 5 4)) 2 (↑a34393292928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34393292928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34393292928 a34393292930 (by decide +kernel) (cube_mono a34393292930 a34528037030 (by decide +kernel) r150))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34393292928 a34393292930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292930 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292928 a34393292936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292936 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34393292928 a34393292960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292960 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292928 a34393292928 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292928 a34393293440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393293440 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34393292928 a34393294976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393294976 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292928 a34393301120 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34393325600 a34393301120 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a34393292928 a34393325696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393325696 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34393292928 a34393424000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393424000 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34393292928 a34393817216 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817216 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292928 a34395390080 ((2,2),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a34393292928 a34401681536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34401681536 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34393292928 a34393292928 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292928 a34527510656 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510656 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292928 a34930163840 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163840 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a34393292928 a36540776576 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776576 a37145282696 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a34393292928 a42983227520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227520 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34393292928 a34393292928 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292928 a171832246400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246400 a725883159170 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a34393292928 a584149106816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106816 a725883159170 (by decide +kernel) r132))

def a687194767392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,2),false),((4,3),false)}

def a687194767394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,2),false),((4,3),false)}

def a687194767400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,2),false),((4,3),false)}

def a687194767904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,2),false),((4,3),false)}

def a687194769440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,2),false),((4,3),false)}

def a687194775584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,2),false),((4,3),false)}

def a687194800160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,2),false),((4,3),false)}

def a687194898464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,2),false),((4,3),false)}

def a687195291680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,2),false),((4,3),false)}

def a687228321824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,2),false),((4,3),false)}

def a687328985120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,2),false),((4,3),false)}

def a713099315240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r311 : RobS (insert first (PHP 5 4)) 2 (↑a687194767392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687194767392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687194767392 a687194767394 (by decide +kernel) (cube_mono a687194767394 a689350672490 (by decide +kernel) r113))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687194767392 a687194767394 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767394 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687194767392 a687194767400 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767400 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687194767392 a687194767392 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767392 a687194767520 ((0,3),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a687194767392 a687194767904 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767904 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687194767392 a687194769440 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769440 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687194767392 a687194775584 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194775584 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a687194767392 a687194800160 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194800160 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687194767392 a687194898464 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898464 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a687194767392 a687195291680 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291680 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767392 a687196864544 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864544 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687194767392 a687203156000 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156000 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687194767392 a687228321824 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321824 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a687194767392 a687328985120 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985120 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767392 a687731638304 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638304 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r129)))
  · exact Or.inl (branch_weaken a687194767392 a689342251040 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251040 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a687194767392 a713099315240 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687194767392 a725883159074 ((4,1),false) (by decide +kernel) (by decide +kernel) r137)
  · exact Or.inl (branch_weaken a687194767392 a687194767392 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767392 a687194767392 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a171798691872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,1),false),((4,2),false)}

def a171798691874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,1),false),((4,2),false)}

def a171798692000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,1),false),((4,2),false)}

def a171798692384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,1),false),((4,2),false)}

def a171798693920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,1),false),((4,2),false)}

def a171798700064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,1),false),((4,2),false)}

def a171798724640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,1),false),((4,2),false)}

def a171798822944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,1),false),((4,2),false)}

def a171807080480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,1),false),((4,2),false)}

def a171832246304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,1),false),((4,2),false)}

def a173946175520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a457422438560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r312 : RobS (insert first (PHP 5 4)) 2 (↑a171798691872 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a171798691872 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171798691872 a171798691874 (by decide +kernel) (cube_mono a171798691874 a171933436070 (by decide +kernel) r138))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171798691872 a171798691874 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691874 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171798691872 a171798691880 ((0,1),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a171798691872 a171798691872 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691872 a171798692000 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798692000 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171798691872 a171798692384 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798692384 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171798691872 a171798693920 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798693920 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171798691872 a171798700064 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798700064 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a171798691872 a171798724640 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798724640 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171798691872 a171798822944 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798822944 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a171798691872 a171799216160 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216160 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171798691872 a171800789024 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800789024 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171798691872 a171807080480 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080480 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a171798691872 a171832246304 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246304 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a171798691872 a171932909600 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909600 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171798691872 a172335562784 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335562784 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171798691872 a173946175520 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946175520 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a171798691872 a457422438560 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a171798691872 a171798691872 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691872 a171798691872 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691872 a725883159074 ((4,3),false) (by decide +kernel) (by decide +kernel) r137)

def a146028888096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false),((4,2),false)}

def a146028888104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,0),false),((4,2),false)}

def a146028888224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,0),false),((4,2),false)}

def a146028888608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((4,0),false),((4,2),false)}

def a146028890144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((4,0),false),((4,2),false)}

def a146028896288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,0),false),((4,2),false)}

def a146028920864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,0),false),((4,2),false)}

def a146029412384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,0),false),((4,2),false)}

def a146037276704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,0),false),((4,2),false)}

def a146163105824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,0),false),((4,2),false)}

def a148176371744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r313 : RobS (insert first (PHP 5 4)) 2 (↑a146028888096 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146028888096 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146028888096 a146028888098 (by decide +kernel) r22)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146028888096 a146028888098 ((0,0),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a146028888096 a146028888104 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888104 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146028888096 a146028888096 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888096 a146028888224 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888224 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146028888096 a146028888608 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888608 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146028888096 a146028890144 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890144 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146028888096 a146028896288 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028896288 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a146028888096 a146028920864 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920864 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146028888096 a146029019168 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019168 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146028888096 a146029412384 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412384 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888096 a146030985248 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985248 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146028888096 a146037276704 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276704 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888096 a146062442528 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442528 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146028888096 a146163105824 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105824 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888096 a146565759008 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759008 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146028888096 a148176371744 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371744 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888096 a146028888096 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888096 a457422438560 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146028888096 a146028888096 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888096 a713099315240 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a549755814048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,3),false)}

def a549755814560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((4,3),false)}

def a549755816096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((4,3),false)}

def a549755822240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((4,3),false)}

def a549755846816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((4,3),false)}

def a549755945120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((4,3),false)}

def a549756338336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((4,3),false)}

def a549757911200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((4,3),false)}

def a549764202656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((4,3),false)}

def a549789368480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((4,3),false)}

def a549890031776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((4,3),false)}

def a550292684960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((4,3),false)}

def a551542620320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551903297696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false),((4,3),false)}

def a551910277280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911713440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

theorem r314 : RobS (insert first (PHP 5 4)) 2 (↑a549755814048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814048 a584250296486 (by decide +kernel) r136)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814048 a584250296486 ((0,0),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a549755814048 a558379434665 ((0,1),false) (by decide +kernel) (by decide +kernel) r139)
  · exact Or.inl (branch_weaken a549755814048 a549755814048 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814048 a549755814048 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814048 a549755814560 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814560 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a549755814048 a549755816096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816096 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a549755814048 a549755822240 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822240 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a549755814048 a549755846816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846816 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814048 a549755945120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945120 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755814048 a549756338336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338336 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755814048 a549757911200 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911200 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814048 a549764202656 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202656 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a549755814048 a549789368480 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368480 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755814048 a549890031776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031776 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755814048 a550292684960 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684960 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814048 a551903297696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297696 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r191)))
  · exact Or.inl (branch_weaken a549755814048 a558345748640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748640 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755814048 a584115552416 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552416 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755814048 a687194767520 ((4,2),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a549755814048 a549755814048 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,2),false)}

def a137438954144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((4,2),false)}

def a137438955680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((4,2),false)}

def a137438961824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((4,2),false)}

def a137438986400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((4,2),false)}

def a137439084704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((4,2),false)}

def a137439477920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((4,2),false)}

def a137441050784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((4,2),false)}

def a137447342240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((4,2),false)}

def a137975824544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((4,2),false)}

def a137977961120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a139586437280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false),((4,2),false)}

theorem r315 : RobS (insert first (PHP 5 4)) 2 (↑a137438953632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438953632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953632 a171933436070 (by decide +kernel) r138)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953632 a171933436070 ((0,0),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a137438953632 a146062574249 ((0,1),false) (by decide +kernel) (by decide +kernel) r140)
  · exact Or.inl (branch_weaken a137438953632 a137438953632 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953632 a137438953632 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953632 a137438954144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954144 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a137438953632 a137438955680 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955680 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a137438953632 a137438961824 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961824 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a137438953632 a137438986400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986400 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a137438953632 a137439084704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084704 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438953632 a137439477920 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477920 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438953632 a137441050784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050784 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a137438953632 a137447342240 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342240 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953632 a137472508064 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508064 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438953632 a137573171360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171360 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438953632 a137975824544 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824544 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a137438953632 a139586437280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437280 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953632 a146028888224 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888224 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438953632 a171798692000 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798692000 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438953632 a137438953632 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953632 a687194767520 ((4,3),false) (by decide +kernel) (by decide +kernel) r18)

def a549755814024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,3),false)}

def a549755814536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((4,3),false)}

def a549755816072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,3),false)}

def a549755822216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((4,3),false)}

def a549755846792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,3),false)}

def a549755945096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,3),false)}

def a549756338312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,3),false)}

def a549757911176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,3),false)}

def a549764202632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,3),false)}

def a549789368456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((4,3),false)}

def a549890031752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,3),false)}

def a550292684936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((4,3),false)}

def a551542620296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551903297672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,3),false)}

def a551910277256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911713416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

theorem r316 : RobS (insert first (PHP 5 4)) 2 (↑a549755814024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814024 a687733743770 (by decide +kernel) r129)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814024 a687733743770 ((0,0),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814024 a558379434665 ((0,2),false) (by decide +kernel) (by decide +kernel) r139)
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814024 a549755814536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814536 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755814024 a549755816072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816072 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755814024 a549755822216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822216 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755814024 a549755846792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a549755945096 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945096 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755814024 a549756338312 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338312 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a549757911176 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911176 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755814024 a549764202632 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202632 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755814024 a549789368456 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368456 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755814024 a549890031752 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031752 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a550292684936 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684936 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755814024 a551903297672 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297672 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r192)))
  · exact Or.inl (branch_weaken a549755814024 a558345748616 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748616 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a549755814024 a584115552392 ((4,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a549755814024 a687194767496 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767496 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755814018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,3),false)}

def a549755814530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,3),false)}

def a549755816066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,3),false)}

def a549755822210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,3),false)}

def a549755846786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,3),false)}

def a549755945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,3),false)}

def a549756338306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,3),false)}

def a549757911170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,3),false)}

def a549764202626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,3),false)}

def a549789368450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,3),false)}

def a549890031746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,3),false)}

def a550292684930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,3),false)}

def a551542620290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551903297666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,3),false)}

def a551910277250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,3),false),((4,3),false)}

def a551911713410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,3),false),((4,3),false)}

theorem r317 : RobS (insert first (PHP 5 4)) 2 (↑a549755814018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814018 a687733743770 (by decide +kernel) r129)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814018 a687733743770 ((0,1),false) (by decide +kernel) (by decide +kernel) r129)
  · exact Or.inl (branch_weaken a549755814018 a584250296486 ((0,2),false) (by decide +kernel) (by decide +kernel) r136)
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814018 a549755814530 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755814018 a549755816066 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755814018 a549755822210 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822210 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755814018 a549755846786 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549755945090 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549756338306 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338306 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755814018 a549757911170 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911170 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755814018 a549764202626 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202626 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755814018 a549789368450 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368450 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549890031746 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031746 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755814018 a550292684930 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684930 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755814018 a551903297666 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297666 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r193)))
  · exact Or.inl (branch_weaken a549755814018 a558345748610 ((4,0),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a549755814018 a584115552386 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115552386 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549755814018 a687194767490 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767490 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,2),false)}

def a137438954024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((4,2),false)}

def a137438955560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,2),false)}

def a137438961704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,2),false)}

def a137438986280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((4,2),false)}

def a137439084584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,2),false)}

def a137439477800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,2),false)}

def a137441050664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,2),false)}

def a137447342120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((4,2),false)}

def a137472507944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((4,2),false)}

def a137573171240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,2),false)}

def a137975824424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,2),false)}

def a137977961000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a139586437160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false),((4,2),false)}

def a140024750120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r318 : RobS (insert first (PHP 5 4)) 2 (↑a137438953512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438953512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953512 a689350672490 (by decide +kernel) r113)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953512 a689350672490 ((0,0),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a137438953512 a137438953512 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953512 a137438953512 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953512 a146062574249 ((0,3),false) (by decide +kernel) (by decide +kernel) r140)
  · exact Or.inl (branch_weaken a137438953512 a137438954024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954024 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a137438953512 a137438955560 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955560 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a137438953512 a137438961704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961704 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a137438953512 a137438986280 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986280 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438953512 a137439084584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084584 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438953512 a137439477800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477800 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a137438953512 a137441050664 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050664 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a137438953512 a137447342120 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342120 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438953512 a137472507944 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507944 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438953512 a137573171240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953512 a137975824424 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824424 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a137438953512 a139586437160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437160 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438953512 a146028888104 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888104 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137438953512 a171798691880 ((4,1),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a137438953512 a137438953512 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953512 a687194767400 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767400 a689350672490 (by decide +kernel) r113))

def a137438953506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,2),false)}

def a137438954018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,2),false)}

def a137438955554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,2),false)}

def a137438961698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,2),false)}

def a137438986274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((4,2),false)}

def a137439084578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,2),false)}

def a137439477794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,2),false)}

def a137441050658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,2),false)}

def a137447342114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((4,2),false)}

def a137472507938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,2),false)}

def a137573171234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,2),false)}

def a137975824418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,2),false)}

def a137977960994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a139586437154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false),((4,2),false)}

def a140024750114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r319 : RobS (insert first (PHP 5 4)) 2 (↑a137438953506 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438953506 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953506 a689350672490 (by decide +kernel) r113)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953506 a137438953506 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953506 a689350672490 ((0,1),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a137438953506 a137438953506 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953506 a171933436070 ((0,3),false) (by decide +kernel) (by decide +kernel) r138)
  · exact Or.inl (branch_weaken a137438953506 a137438954018 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954018 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438953506 a137438955554 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955554 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438953506 a137438961698 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961698 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a137438953506 a137438986274 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986274 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438953506 a137439084578 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084578 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a137438953506 a137439477794 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477794 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438953506 a137441050658 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050658 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438953506 a137447342114 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342114 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438953506 a137472507938 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507938 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953506 a137573171234 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171234 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438953506 a137975824418 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824418 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a137438953506 a139586437154 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437154 a689350672490 (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a137438953506 a146028888098 ((4,0),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a137438953506 a171798691874 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798691874 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137438953506 a137438953506 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953506 a687194767394 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767394 a689350672490 (by decide +kernel) r113))

#print axioms r319

end RUPResearch.KernelDominance6
