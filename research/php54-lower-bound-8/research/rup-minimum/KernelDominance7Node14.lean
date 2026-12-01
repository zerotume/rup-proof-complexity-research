import KernelDominance7Node13

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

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

def a171932909696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933436070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

theorem r224 : RobS (insert first (PHP 5 4)) 2 (↑a137573171328 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573171328 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171328 a137573171330 (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171328 a137573171330 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171328 a137573171336 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171336 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171328 a137573171360 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171360 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a137573171840 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573203970 a137573171840 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a137573171328 a137573173376 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173376 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573179520 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179520 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171328 a137573204096 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573204096 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573302400 ((2,0),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a137573171328 a137573695616 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695616 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137575268480 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268480 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171328 a137581559936 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137581559936 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137606725760 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725760 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a138110042240 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042240 a138112147610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a137573171328 a139720654976 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654976 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171328 a146163105920 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105920 a713099315336 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a137573171328 a171932909696 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171932909696) (by decide +kernel) (transport p5_43012 p4_1230 a2097674 a171932909696 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a137573171328 a137573171328 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171328 a687328985216 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985216 a713099315336 (by decide +kernel) r106))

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

theorem r225 : RobS (insert first (PHP 5 4)) 2 (↑a137472508032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137472508032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472508032 a137472508034 (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472508032 a137472508034 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472508032 a137472508040 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508040 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472508032 a137472508064 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508064 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a137472508544 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508544 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137472508032 a137472510080 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137472540680 a137472510080 (by decide +kernel) (by decide +kernel) r46))
  · exact Or.inl (branch_weaken a137472508032 a137472516224 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516224 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472508032 a137472540800 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472540800 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472639104 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472639104 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137472508032 a137473032320 ((2,1),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a137472508032 a137474605184 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605184 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472508032 a137480896640 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137480896640 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a137606725760 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725760 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a138009378944 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378944 a138011484314 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a137472508032 a139619991680 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991680 a140024750240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750240) (by decide +kernel) (transport p5_30124 p4_3012 a551911719530 a140024750240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472508032 a146062442624 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442624 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137472508032 a171832246400 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171832246400) (by decide +kernel) (transport p5_43012 p4_1203 a8396810 a171832246400 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a137472508032 a137472508032 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472508032 a687228321920 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321920 a725883159170 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159170) (by decide +kernel) (transport p5_40123 p4_3120 a551911719530 a725883159170 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a43083890816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084417190 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

theorem r226 : RobS (insert first (PHP 5 4)) 2 (↑a8724152448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8724152448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8724152448 a8724152450 (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8724152448 a8724152450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724152456 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152456 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8724152448 a8724152480 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152480 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a8724152960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152960 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8724152448 a8724154496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724154496 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724160640 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8724185120 a8724160640 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a8724152448 a8724185216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185216 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8724283520 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283520 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8724152448 a8724676736 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676736 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8726249600 ((2,2),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a8724152448 a8732541056 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732541056 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152448 a8757706880 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706880 a8757838505 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a9261023360 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023360 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a8724152448 a10871636096 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636096 a11425415810 (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a8724152448 a8724152448 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152448 a43083890816 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43083890816) (by decide +kernel) (transport p5_43012 p4_1032 a2097674 a43083890816 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a8724152448 a146163105920 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105920 a713099315336 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8724152448 a558479966336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966336 a713099315336 (by decide +kernel) r106))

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

def a725883159074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r227 : RobS (insert first (PHP 5 4)) 2 (↑a687194767392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a687194767392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687194767392 a687194767394 (by decide +kernel) (cube_mono a687194767394 a689350672490 (by decide +kernel) r92))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687194767392 a687194767394 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767394 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687194767392 a687194767400 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767400 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687194767392 a687194767392 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767392 a687194767520 ((0,3),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a687194767392 a687194767904 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767904 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687194767392 a687194769440 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769440 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687194767392 a687194775584 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194775584 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a687194767392 a687194800160 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194800160 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687194767392 a687194898464 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898464 a725883159074 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159074) (by decide +kernel) (transport p5_40123 p4_2130 a551911719530 a725883159074 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767392 a687195291680 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291680 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a687194767392 a687196864544 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196864544 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687194767392 a687203156000 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203156000 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687194767392 a687228321824 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321824 a725883159074 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159074) (by decide +kernel) (transport p5_40123 p4_2130 a551911719530 a725883159074 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a687194767392 a687328985120 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985120 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a687194767392 a687731638304 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638304 a687733774880 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a687733743770 a687733774880 (by decide +kernel) (by decide +kernel) r104)))
  · exact Or.inl (branch_weaken a687194767392 a689342251040 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342251040 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a687194767392 a713099315240 ((4,0),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a687194767392 a725883159074 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883159074) (by decide +kernel) (transport p5_40123 p4_2130 a551911719530 a725883159074 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a687194767392 a687194767392 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767392 a687194767392 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

def a457422438560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r228 : RobS (insert first (PHP 5 4)) 2 (↑a146028888096 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146028888096 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146028888096 a146028888098 (by decide +kernel) r14)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146028888096 a146028888098 ((0,0),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a146028888096 a146028888104 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888104 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146028888096 a146028888096 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888096 a146028888224 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888224 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146028888096 a146028888608 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888608 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146028888096 a146028890144 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890144 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146028888096 a146028896288 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028896288 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a146028888096 a146028920864 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920864 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146028888096 a146029019168 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019168 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146028888096 a146029412384 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412384 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a146028888096 a146030985248 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985248 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146028888096 a146037276704 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276704 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888096 a146062442528 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442528 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146028888096 a146163105824 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105824 a713099315240 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a146028888096 a146565759008 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759008 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146028888096 a148176371744 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371744 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888096 a146028888096 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888096 a457422438560 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146028888096 a146028888096 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888096 a713099315240 ((4,3),false) (by decide +kernel) (by decide +kernel) r109)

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

def a584115552416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,1),false),((4,3),false)}

def a584250296486 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

theorem r229 : RobS (insert first (PHP 5 4)) 2 (↑a549755814048 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814048 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814048 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814048 a584250296486 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549755814048 a558379434665 ((0,1),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a549755814048 a549755814048 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814048 a549755814048 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814048 a549755814560 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814560 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a549755814048 a549755816096 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816096 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a549755814048 a549755822240 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822240 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a549755814048 a549755846816 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846816 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814048 a549755945120 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945120 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755814048 a549756338336 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338336 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814048 a549757911200 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911200 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814048 a549764202656 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202656 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a549755814048 a549789368480 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368480 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755814048 a549890031776 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031776 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814048 a550292684960 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684960 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814048 a551903297696 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297696 a551911713440 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911727210 a551911713440 (by decide +kernel) (by decide +kernel) r137)))
  · exact Or.inl (branch_weaken a549755814048 a558345748640 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748640 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755814048 a584115552416 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115552416) (by decide +kernel) (transport p5_40123 p4_3120 a8714 a584115552416 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a549755814048 a687194767520 ((4,2),false) (by decide +kernel) (by decide +kernel) r12)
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

def a171798692000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,1),false),((4,2),false)}

theorem r230 : RobS (insert first (PHP 5 4)) 2 (↑a137438953632 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438953632 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953632 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953632 a171933436070 ((0,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137438953632 a146062574249 ((0,1),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a137438953632 a137438953632 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953632 a137438953632 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953632 a137438954144 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954144 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438953632 a137438955680 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955680 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438953632 a137438961824 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961824 a137985925280 (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a137438953632 a137438986400 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986400 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438953632 a137439084704 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084704 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137438953632 a137439477920 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477920 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953632 a137441050784 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050784 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438953632 a137447342240 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342240 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953632 a137472508064 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508064 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137438953632 a137573171360 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171360 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953632 a137975824544 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824544 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a137438953632 a139586437280 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437280 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953632 a146028888224 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888224 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137438953632 a171798692000 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798692000) (by decide +kernel) (transport p5_40123 p4_2130 a8714 a171798692000 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a137438953632 a137438953632 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953632 a687194767520 ((4,3),false) (by decide +kernel) (by decide +kernel) r12)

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

def a584115552392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false),((4,3),false)}

theorem r231 : RobS (insert first (PHP 5 4)) 2 (↑a549755814024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814024 a687733743770 (by decide +kernel) r104)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814024 a687733743770 ((0,0),false) (by decide +kernel) (by decide +kernel) r104)
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814024 a558379434665 ((0,2),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a549755814024 a549755814024 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814024 a549755814536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814536 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755814024 a549755816072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816072 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755814024 a549755822216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822216 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755814024 a549755846792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846792 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a549755945096 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945096 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755814024 a549756338312 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338312 a551910277256 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277256) (by decide +kernel) (transport p5_20134 p4_1023 a551911719530 a551910277256 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a549757911176 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911176 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755814024 a549764202632 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202632 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755814024 a549789368456 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368456 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755814024 a549890031752 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031752 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814024 a550292684936 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684936 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755814024 a551903297672 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297672 a551911713416 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911721066 a551911713416 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a549755814024 a558345748616 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748616 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a549755814024 a584115552392 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115552392) (by decide +kernel) (transport p5_04123 p4_1302 a2570 a584115552392 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a549755814024 a687194767496 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767496 a687733743770 (by decide +kernel) r104))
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

def a584115552386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,1),false),((4,3),false)}

theorem r232 : RobS (insert first (PHP 5 4)) 2 (↑a549755814018 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755814018 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755814018 a687733743770 (by decide +kernel) r104)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814018 a687733743770 ((0,1),false) (by decide +kernel) (by decide +kernel) r104)
  · exact Or.inl (branch_weaken a549755814018 a584250296486 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549755814018 a549755814018 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755814018 a549755814530 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755814018 a549755816066 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755814018 a549755822210 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822210 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755814018 a549755846786 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549755945090 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755945090 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549756338306 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338306 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549757911170 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549757911170 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755814018 a549764202626 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202626 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755814018 a549789368450 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368450 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a549890031746 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031746 a584250296486 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584250296486) (by decide +kernel) (transport p5_04123 p4_3021 a551911719530 a584250296486 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755814018 a550292684930 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684930 a687733743770 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a549755814018 a551903297666 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297666 a551911713410 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a549755814018 a558345748610 ((4,0),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a549755814018 a584115552386 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584115552386) (by decide +kernel) (transport p5_04123 p4_3012 a8714 a584115552386 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a549755814018 a687194767490 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767490 a687733743770 (by decide +kernel) r104))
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

def a171798691880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false),((4,2),false)}

theorem r233 : RobS (insert first (PHP 5 4)) 2 (↑a137438953512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438953512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953512 a689350672490 (by decide +kernel) r92)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953512 a689350672490 ((0,0),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a137438953512 a137438953512 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953512 a137438953512 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953512 a146062574249 ((0,3),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a137438953512 a137438954024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954024 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a137438953512 a137438955560 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955560 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a137438953512 a137438961704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961704 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a137438953512 a137438986280 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986280 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438953512 a137439084584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084584 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137438953512 a137439477800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477800 a137985925160 (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a137438953512 a137441050664 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050664 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a137438953512 a137447342120 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342120 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438953512 a137472507944 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507944 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137438953512 a137573171240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953512 a137975824424 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824424 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r141)))
  · exact Or.inl (branch_weaken a137438953512 a139586437160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437160 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438953512 a146028888104 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888104 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a137438953512 a171798691880 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798691880) (by decide +kernel) (transport p5_04123 p4_1203 a2570 a171798691880 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a137438953512 a137438953512 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953512 a687194767400 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767400 a689350672490 (by decide +kernel) r92))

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

def a171798691874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,1),false),((4,2),false)}

theorem r234 : RobS (insert first (PHP 5 4)) 2 (↑a137438953506 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438953506 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953506 a689350672490 (by decide +kernel) r92)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953506 a137438953506 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953506 a689350672490 ((0,1),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a137438953506 a137438953506 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953506 a171933436070 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137438953506 a137438954018 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954018 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438953506 a137438955554 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955554 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438953506 a137438961698 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961698 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a137438953506 a137438986274 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986274 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438953506 a137439084578 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084578 a137985925154 (by decide +kernel) r126))
  · exact Or.inl (branch_weaken a137438953506 a137439477794 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477794 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953506 a137441050658 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050658 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438953506 a137447342114 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447342114 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438953506 a137472507938 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507938 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953506 a137573171234 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171234 a171933436070 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171933436070) (by decide +kernel) (transport p5_04123 p4_2031 a551911719530 a171933436070 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137438953506 a137975824418 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824418 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a137438953506 a139586437154 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437154 a689350672490 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a137438953506 a146028888098 ((4,0),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a137438953506 a171798691874 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171798691874) (by decide +kernel) (transport p5_04123 p4_2013 a8714 a171798691874 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a137438953506 a137438953506 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953506 a687194767394 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767394 a689350672490 (by decide +kernel) r92))

def a558345748482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,3),false)}

def a558345748490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,3),false)}

def a558345748514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,3),false)}

def a558345748994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false),((4,3),false)}

def a558346272770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false),((4,3),false)}

def a558479966210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a661963939874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r235 : RobS (insert first (PHP 5 4)) 2 (↑a558345748482 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345748482 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748482 a558345748490 (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r93))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748482 a558345748490 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558345748482 a558345748514 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748514 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558345748482 a558345748610 ((0,3),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a558345748482 a558345748994 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748994 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a558345748482 a558345750530 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a558345748482 a558345756674 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756674 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558345781250 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345781250 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558345748482 a558345879554 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879554 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558345748482 a558346272770 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272770 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a558345748482 a558347845634 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845634 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a558354137090 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137090 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558345748482 a558379302914 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558345748482 a558479966210 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966210 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a558345748482 a558882619394 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619394 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345748482 a560493232130 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493232130 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748482 a661963939874 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345748482 a713099315210 ((4,2),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a558345748482 a558345748482 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146028888066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,2),false)}

def a146028888074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,2),false)}

def a146028888194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,2),false)}

def a146028888578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false),((4,2),false)}

def a146028890114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,2),false)}

def a146028896258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false),((4,2),false)}

def a146028920834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false),((4,2),false)}

def a146029412354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,2),false)}

def a146037276674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,0),false),((4,2),false)}

def a146163105794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148176371714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a457422438530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r236 : RobS (insert first (PHP 5 4)) 2 (↑a146028888066 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146028888066 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146028888066 a146028888074 (by decide +kernel) (cube_mono a146028888074 a146567864474 (by decide +kernel) r105))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146028888066 a146028888066 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888066 a146028888074 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888074 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146028888066 a146028888098 ((0,2),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a146028888066 a146028888194 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888194 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146028888066 a146028888578 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888578 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a146028888066 a146028890114 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890114 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a146028888066 a146028896258 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028896258 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146028888066 a146028920834 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028920834 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146029019138 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019138 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146028888066 a146029412354 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412354 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a146028888066 a146030985218 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985218 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146028888066 a146037276674 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276674 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146062442498 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442498 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146028888066 a146163105794 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105794 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a146028888066 a146565758978 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565758978 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146028888066 a148176371714 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176371714 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146028888066 a146028888066 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888066 a457422438530 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146028888066 a146028888066 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888066 a713099315210 ((4,3),false) (by decide +kernel) (by decide +kernel) r112)

def a8589934722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false)}

def a8589935234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,0),false)}

def a8589936770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,0),false)}

def a8589942914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,0),false)}

def a8589967490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,0),false)}

def a8590065794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,0),false)}

def a8590459010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,0),false)}

def a8592031874 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,0),false)}

def a8598323330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,0),false)}

def a8623489154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,0),false)}

def a8623663490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a10737418370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,0),false)}

def a42949673090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,1),false)}

theorem r237 : RobS (insert first (PHP 5 4)) 2 (↑a8589934722 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934722 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934722 a146567864474 (by decide +kernel) r105)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a146567864474 ((0,1),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a8589934722 a43084417190 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a8589935234 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8589934722 a8589936770 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936770 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8589942914 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942914 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589934722 a8589967490 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8590065794 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065794 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a8589934722 a8590459010 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590459010 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8592031874 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031874 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589934722 a8598323330 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323330 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8623489154 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489154 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a8589934722 a8724152450 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152450 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a9126805634 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805634 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589934722 a10737418370 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418370 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934722 a8589934722 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934722 a42949673090 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949673090) (by decide +kernel) (transport p5_40123 p4_0132 a8714 a42949673090 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a8589934722 a146028888194 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888194 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589934722 a558345748610 ((4,3),false) (by decide +kernel) (by decide +kernel) r13)

def a8589934626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false)}

def a8589935138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,0),false)}

def a8589936674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,0),false)}

def a8589942818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,0),false)}

def a8589967394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((4,0),false)}

def a8590065698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,0),false)}

def a8590458914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,0),false)}

def a8592031778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,0),false)}

def a8598323234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((4,0),false)}

def a8623489058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,0),false)}

def a8623663394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8724152354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,0),false)}

def a9126805538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,0),false)}

def a10737418274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false),((4,0),false)}

def a42949672994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,1),false)}

theorem r238 : RobS (insert first (PHP 5 4)) 2 (↑a8589934626 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934626 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934626 a560501653610 (by decide +kernel) r93)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934626 a8589934626 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934626 a560501653610 ((0,1),false) (by decide +kernel) (by decide +kernel) r93)
  · exact Or.inl (branch_weaken a8589934626 a8589934626 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934626 a43084417190 ((0,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8589934626 a8589935138 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935138 a8634565154 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a8589934626 a8589936674 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936674 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a8589942818 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942818 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a8589967394 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967394 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589934626 a8590065698 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065698 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a8589934626 a8590458914 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458914 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a8592031778 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031778 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a8598323234 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323234 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589934626 a8623489058 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489058 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a8589934626 a8724152354 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152354 a43084417190 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43084417190) (by decide +kernel) (transport p5_04123 p4_0231 a551911719530 a43084417190 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a9126805538 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805538 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8589934626 a10737418274 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418274 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589934626 a8589934626 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934626 a42949672994 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949672994) (by decide +kernel) (transport p5_40123 p4_0123 a8714 a42949672994 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a8589934626 a146028888098 ((4,2),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a8589934626 a558345748514 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748514 a560501653610 (by decide +kernel) r93))

def a8589934602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false)}

def a8589935114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,0),false)}

def a8589936650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,0),false)}

def a8589942794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,0),false)}

def a8589967370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,0),false)}

def a8590065674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,0),false)}

def a8590458890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,0),false)}

def a8592031754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,0),false)}

def a8598323210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,0),false)}

def a8623489034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,0),false)}

def a8623663370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8724152330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,0),false)}

def a9126805514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,0),false)}

def a10737418250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,0),false)}

def a42949672970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,1),false)}

theorem r239 : RobS (insert first (PHP 5 4)) 2 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8589934602 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934602 a560501653610 (by decide +kernel) r93)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a560501653610 ((0,2),false) (by decide +kernel) (by decide +kernel) r93)
  · exact Or.inl (branch_weaken a8589934602 a146567864474 ((0,3),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a8589934602 a8589935114 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a8589934602 a8589936650 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936650 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8589934602 a8589942794 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942794 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589934602 a8589967370 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967370 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589934602 a8590065674 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065674 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a8589934602 a8590458890 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458890 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8589934602 a8592031754 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031754 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589934602 a8598323210 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323210 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589934602 a8623489034 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r145)))
  · exact Or.inl (branch_weaken a8589934602 a8724152330 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a713099315210 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8589934602 a9126805514 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589934602 a10737418250 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418250 a560501653610 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a8589934602 a8589934602 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934602 a42949672970 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42949672970) (by decide +kernel) (transport p5_04123 p4_0123 a2570 a42949672970 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a8589934602 a146028888074 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888074 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a8589934602 a558345748490 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748490 a560501653610 (by decide +kernel) r93))

#print axioms r239

end RUPResearch.KernelDominance7
