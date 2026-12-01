import KernelDominance4Node1

namespace RUPResearch.KernelDominance4

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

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

def a549789368330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,3),false)}

def a551945273450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

theorem r32 : RobS (insert first (PHP 5 4)) 2 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554442 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a551945273450 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a33554442 a138011484314 ((0,3),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a33554442 a33554954 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977930394 a8634565130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a33554442 a33556490 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977930394 a8623663370 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a33554442 a33562634 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977930394 a8623663370 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a33554442 a33587210 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a33685514 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977930394 a8623663370 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a33554442 a34078730 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977930394 a8634565130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a33554442 a35651594 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651594 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977930394 a8634565130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a33554442 a41943050 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03214 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a33554442 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a167772170 ((3,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a33554442 a570425354 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a33554442 a2181038090 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2181038090) (by decide +kernel) (transport p5_03124 p4_0132 a8714 a2181038090 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a33554442 a8623489034 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977930394 a8623663370 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a33554442 a34393292810 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292810 a37145282570 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a37145282570) (by decide +kernel) (transport p5_30124 p4_0231 a551911719530 a37145282570 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554442 a137472507914 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a33554442 a549789368330 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551945273450) (by decide +kernel) (transport p5_03124 p4_0123 a551911719530 a551945273450 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a537395714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false)}

def a34359771138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,1),false)}

def a34359771146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,1),false)}

def a34359771170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((4,1),false)}

def a34359771266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,1),false)}

def a34359771650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((4,1),false)}

def a34359773186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,1),false)}

def a34359779330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((4,1),false)}

def a34359902210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((4,1),false)}

def a34360295426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,1),false)}

def a34361868290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((4,1),false)}

def a34368159746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((4,1),false)}

def a34393325570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((4,1),false)}

def a34493988866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,1),false)}

def a34494515366 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494522890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34896642050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,1),false)}

def a36507254786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,3),false),((4,1),false)}

def a171798724610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,1),false),((4,2),false)}

def a584115585026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,1),false),((4,3),false)}

def a586271457386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r33 : RobS (insert first (PHP 5 4)) 2 (↑a34359771138 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34359771138 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359771138 a34359771146 (by decide +kernel) (cube_mono a34359771146 a586271457386 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586271457386) (by decide +kernel) (transport p5_04123 p4_1023 a551911719530 a586271457386 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359771138 a34359771138 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771138 a34359771146 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771146 a586271457386 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586271457386) (by decide +kernel) (transport p5_04123 p4_1023 a551911719530 a586271457386 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359771138 a34359771170 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771170 a586271457386 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586271457386) (by decide +kernel) (transport p5_04123 p4_1023 a551911719530 a586271457386 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359771138 a34359771266 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771266 a34494515366 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977962650 a34494515366 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a34359771138 a34359771650 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771650 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a34359771138 a34359773186 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359773186 a34494515366 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977962650 a34494515366 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a34359771138 a34359779330 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359779330 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a34359771138 a34359771138 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771138 a34359902210 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359902210 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a34359771138 a34360295426 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360295426 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a34359771138 a34361868290 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a137447344130 a34361868290 (by decide +kernel) (by decide +kernel) r8))
  · exact Or.inl (branch_weaken a34359771138 a34368159746 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368159746 a586271457386 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586271457386) (by decide +kernel) (transport p5_04123 p4_1023 a551911719530 a586271457386 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359771138 a34393325570 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393325570 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a34359771138 a34493988866 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493988866 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a34359771138 a34896642050 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137573203970 a34896642050 (by decide +kernel) (by decide +kernel) r6))
  · exact Or.inl (branch_weaken a34359771138 a36507254786 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a36507254786) (by decide +kernel) (transport p5_13042 p4_3012 a537395714 a36507254786 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a34359771138 a42949705730 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705730 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a146567864474 a42983401730 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a34359771138 a34359771138 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359771138 a171798724610 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798724610 a457422438530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a457422438530) (by decide +kernel) (transport p5_40123 p4_0123 a551911719530 a457422438530 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34359771138 a584115585026 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115585026 a586271457386 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a586271457386) (by decide +kernel) (transport p5_04123 p4_1023 a551911719530 a586271457386 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a137438986370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,2),false)}

theorem r34 : RobS (insert first (PHP 5 4)) 2 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32898 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32898 a137977962650 (by decide +kernel) r15)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32898 a32898 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a137977962650 ((0,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a32898 a34494515366 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977962650 a34494515366 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a32898 a32898 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a33410 ((1,0),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a32898 a34946 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34946 a34494515366 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977962650 a34494515366 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a32898 a41090 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a41090 a137977962650 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a32898 a32898 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32898 a163970 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163970 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a557186 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557186 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a2130050 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130050 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0213 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a32898 a8421506 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421506 a551542620290 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a32898 a33587330 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a32898 a134250626 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977962650 a34494515366 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a32898 a536903810 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903810 a137977962650 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a32898 a2147516546 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147516546) (by decide +kernel) (transport p5_01324 p4_3012 a131594 a2147516546 (by decide +kernel) RUPResearch.KernelBase.r12)))
  · exact Or.inl (branch_weaken a32898 a8589967490 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967490 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977962650 a8623663490 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a32898 a34359771266 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359771266 a34494515366 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977962650 a34494515366 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a32898 a137438986370 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986370 a137977962650 (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a32898 a549755846786 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846786 a551910277250 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551910277250) (by decide +kernel) (transport p5_20134 p4_0123 a551911719530 a551910277250 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

def a11425415810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a34359739010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,1),false)}

def a34494483110 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,1),false),((3,1),false),((4,1),false)}

def a137438954114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,2),false)}

theorem r35 : RobS (insert first (PHP 5 4)) 2 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a642 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a642 a137977930394 (by decide +kernel) r16)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a642 a642 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a137977930394 ((0,1),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a642 a34494483110 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977930394 a34494483110 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a642 a642 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a642 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a642 a2690 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2690 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a8834 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8834 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0213 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a33410 ((1,3),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a642 a131714 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131714 a11425415810 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a11425415810) (by decide +kernel) (transport p5_30124 p4_3120 a551911719530 a11425415810 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a524930 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524930 a34494483110 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977930394 a34494483110 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a642 a2097794 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097794 a137977930394 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a642 a8389250 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389250 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a642 a33555074 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a642 a134218370 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218370 a34494483110 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977930394 a34494483110 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a642 a536871554 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871554 a137977930394 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a642 a2147484290 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147484290) (by decide +kernel) (transport p5_01324 p4_0312 a524810 a2147484290 (by decide +kernel) RUPResearch.KernelBase.r14)))
  · exact Or.inl (branch_weaken a642 a8589935234 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935234 a8634565250 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977962650 a8634565250 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a642 a34359739010 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359739010 a34494483110 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977930394 a34494483110 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a642 a137438954114 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438954114 a137977930394 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a642 a549755814530 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814530 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549755815938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,3),false)}

def a549755815946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,3),false)}

def a549755815970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,3),false)}

def a549755816450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,3),false)}

def a549755824130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,3),false)}

def a549755848706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,3),false)}

def a549755947010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,3),false)}

def a549756340226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,3),false)}

def a549764204546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,3),false)}

def a549789370370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,3),false)}

def a551903299586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,3),false)}

def a551911721066 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a584115554306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,3),false)}

def a687194769410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false),((4,3),false)}

theorem r36 : RobS (insert first (PHP 5 4)) 2 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549755815938 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755815938 a549755815946 (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755815946 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815946 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755815970 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815970 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755816066 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816066 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755816450 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755816450 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755815938 a549755824130 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755824130 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755848706 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755848706 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755947010 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755947010 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549755815938 a549756340226 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340226 a584250296486 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549755815938 a549757913090 ((2,2),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a549755815938 a549764204546 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549789370370 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789370370 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549755815938 a549890033666 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549755815938 a550292686850 ((3,2),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a549755815938 a551903299586 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551903299586) (by decide +kernel) (transport p5_34012 p4_3012 a537395714 a551903299586 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a549755815938 a558345750530 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750530 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a687733743770 a558379477250 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549755815938 a584115554306 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584115554306 a584250296486 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a687733743770 a584250296486 (by decide +kernel) (by decide +kernel) r11)))
  · exact Or.inl (branch_weaken a549755815938 a687194769410 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769410 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549755815938 a549755815938 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a2149582850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false)}

def a137438955522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,2),false)}

def a137438955530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,2),false)}

def a137438955554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,2),false)}

def a137438955650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,2),false)}

def a137438956034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((4,2),false)}

def a137438963714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((4,2),false)}

def a137438988290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((4,2),false)}

def a137439086594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((4,2),false)}

def a137439479810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((4,2),false)}

def a137441052674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false)}

def a137472509954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((4,2),false)}

def a137975826434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,2),false)}

def a137977931930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a137977960994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a139586439170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,3),false),((4,2),false)}

def a146028890114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false),((4,2),false)}

def a146062616834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a171798693890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false),((4,2),false)}

theorem r37 : RobS (insert first (PHP 5 4)) 2 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137438955522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438955522 a137438955530 (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a137438955530 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955530 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a137438955554 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955554 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a137438955650 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955650 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a137438956034 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438956034 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a137438963714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438963714 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a137438988290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438988290 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a137439086594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439086594 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a146567864474 a146062616834 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137438955522 a137439479810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479810 a171933436070 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a146567864474 a171933436070 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137438955522 a137441052674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a137447344130 ((2,3),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a137438955522 a137472509954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472509954 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a146567864474 a146062616834 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137438955522 a137573173250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173250 a171933436070 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a146567864474 a171933436070 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137438955522 a137975826434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975826434 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a137438955522 a139586439170 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a139586439170) (by decide +kernel) (transport p5_01432 p4_0123 a2149582850 a139586439170 (by decide +kernel) RUPResearch.KernelBase.r22)))
  · exact Or.inl (branch_weaken a137438955522 a146028890114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028890114 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a146567864474 a146062616834 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137438955522 a171798693890 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798693890 a171933436070 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a146567864474 a171933436070 (by decide +kernel) (by decide +kernel) r12)))
  · exact Or.inl (branch_weaken a137438955522 a137438955522 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438955522 a687194769410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194769410 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false)}

def a33290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,3),false)}

def a8389130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,3),false)}

def a134218250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,1),false)}

def a536871434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,2),false)}

def a2147484170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,3),false)}

def a34359738890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,1),false)}

def a137438953994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,2),false)}

def a549755814410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,3),false)}

theorem r38 : RobS (insert first (PHP 5 4)) 2 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a522 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a522 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a522 a522 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a522 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a551911719530 ((0,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24))
  · exact Or.inl (branch_weaken a522 a137977930394 ((0,3),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a522 a522 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a522 a2570 ((1,1),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a522 a8714 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8714 a137977930394 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a522 a33290 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33290 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131594 a11425415690 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a11425415690) (by decide +kernel) (transport p5_30124 p4_1230 a551911719530 a11425415690 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a522 a524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524810 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a2097674 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097674 a137977930394 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a522 a8389130 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389130 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a522 a33554954 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977930394 a8634565130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a134218250 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a536871434 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871434 a137977930394 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a522 a2147484170 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2147484170) (by decide +kernel) (transport p5_01324 p4_0132 a2097674 a2147484170 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a522 a8589935114 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935114 a8634565130 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977930394 a8634565130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a34359738890 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738890 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a522 a137438953994 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953994 a137977930394 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a522 a549755814410 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814410 a551911719530 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911719530) (by decide +kernel) RUPResearch.KernelBase.r24)))

def a536872962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false)}

def a536872970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,2),false)}

def a536872994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,2),false)}

def a536873090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,2),false)}

def a536873474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((3,2),false)}

def a536881154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((3,2),false)}

def a536905730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,2),false)}

def a537004034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((3,2),false)}

def a537397250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false)}

def a538970114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false)}

def a570427394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,2),false)}

def a671090690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((3,2),false)}

def a2684356610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((3,3),false)}

def a9126807554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,0),false)}

def a9160534274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false)}

def a34896611330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,1),false)}

def a35031353510 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

theorem r39 : RobS (insert first (PHP 5 4)) 2 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536872962 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536872962 a536872970 (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536872962 a536872962 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536872970 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872970 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a536872994 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872994 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a536873090 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873090 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a536873474 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873474 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a536881154 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536881154 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a536905730 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536905730 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a537004034 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537004034 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a138011484314 a9160534274 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a536872962 a537397250 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537397250 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a138011484314 a35031353510 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a536872962 a538970114 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a545261570 ((2,3),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a536872962 a570427394 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427394 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a138011484314 a9160534274 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a536872962 a671090690 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671090690 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a138011484314 a35031353510 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a536872962 a536872962 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536872962 a2684356610 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2684356610) (by decide +kernel) (transport p5_30124 p4_2301 a8396810 a2684356610 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a536872962 a9126807554 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807554 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a138011484314 a9160534274 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a536872962 a34896611330 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896611330 a35031353510 (by decide +kernel) (learned_transport p5_01234 p4_2013 first a138011484314 a35031353510 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a536872962 a137975826434 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975826434 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a536872962 a550292686850 ((4,3),false) (by decide +kernel) (by decide +kernel) r7)

def a134250498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false)}

def a134250506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,1),false)}

def a134250530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,1),false)}

def a134251010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((3,1),false)}

def a134252546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((3,1),false)}

def a134258690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((3,1),false)}

def a134381570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((3,1),false)}

def a134774786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,1),false)}

def a136347650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false)}

def a142639106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,1),false)}

def a671121410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,2),false)}

def a2281734146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((3,3),false)}

def a8724185090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,0),false)}

theorem r40 : RobS (insert first (PHP 5 4)) 2 (↑a134250498 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134250498 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134250498 a134250506 (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134250498 a134250498 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a134250506 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134250530 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250530 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a134250626 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250626 a34494515366 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977962650 a34494515366 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134250498 a134251010 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134251010 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134250498 a134252546 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134252546 a34494515366 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a137977962650 a34494515366 (by decide +kernel) (by decide +kernel) r15)))
  · exact Or.inl (branch_weaken a134250498 a134258690 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134258690 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134250498 a134250498 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a134381570 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134381570 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a134250498 a134774786 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134774786 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134250498 a136347650 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a545261570 a136347650 (by decide +kernel) (by decide +kernel) r17))
  · exact Or.inl (branch_weaken a134250498 a142639106 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142639106 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134250498 a167804930 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a134250498 a134250498 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134250498 a671121410 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121410 a551542620290 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a134250498 a2281734146 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2281734146) (by decide +kernel) (transport p5_31024 p4_3102 a2097674 a2281734146 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a134250498 a8724185090 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724185090 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a138011484314 a8757881090 (by decide +kernel) (by decide +kernel) r14)))
  · exact Or.inl (branch_weaken a134250498 a34493988866 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493988866 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0213 first a137977930394 a34494522890 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a134250498 a137573203970 ((4,2),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a134250498 a549890064386 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064386 a552045936746 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a552045936746) (by decide +kernel) (transport p5_03124 p4_1023 a551911719530 a552045936746 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8390658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false)}

def a8390666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false)}

def a8390690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false)}

def a8390786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false)}

def a8391170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false)}

def a8398850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false)}

def a8423426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false)}

def a8521730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false)}

def a8914946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false)}

def a10487810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false)}

def a41945090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false)}

def a142608386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false)}

def a2155874306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,3),false)}

def a8598325250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false)}

def a8634567170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a34368129026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false)}

def a34504837130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false)}

theorem r41 : RobS (insert first (PHP 5 4)) 2 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8390658 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8390658 a8390666 (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8390658 a8390658 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8390666 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390666 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390690 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390690 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390786 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390786 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8391170 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8391170 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a8398850 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8398850 a551911713410 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911713410) (by decide +kernel) (transport p5_10234 p4_0123 a551911719530 a551911713410 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8423426 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8423426 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8390658 a8521730 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521730 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a137977930394 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8390658 a8914946 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8914946 a8634567170 (by decide +kernel) (learned_transport p5_21034 p4_1203 first a137977930394 a8634567170 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8390658 a10487810 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a137977930394 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8390658 a8390658 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8390658 a41945090 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41945090 a8634567170 (by decide +kernel) (learned_transport p5_21034 p4_1203 first a137977930394 a8634567170 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8390658 a142608386 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142608386 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a137977930394 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8390658 a545261570 ((3,2),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a8390658 a2155874306 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2155874306) (by decide +kernel) (transport p5_23014 p4_3012 a537395714 a2155874306 (by decide +kernel) RUPResearch.KernelBase.r21)))
  · exact Or.inl (branch_weaken a8390658 a8598325250 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598325250 a8634567170 (by decide +kernel) (learned_transport p5_21034 p4_1203 first a137977930394 a8634567170 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8390658 a34368129026 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368129026 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a137977930394 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a8390658 a137447344130 ((4,2),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a8390658 a549764204546 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764204546 a551911721066 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a551911721066) (by decide +kernel) (transport p5_01234 p4_1023 a551911719530 a551911721066 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2099202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false)}

def a2099210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false)}

def a2099234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false)}

def a2099330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false)}

def a2099714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false)}

def a2107394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false)}

def a2131970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false)}

def a2230274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false)}

def a2623490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false)}

def a35653634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false)}

def a136316930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false)}

def a8592033794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false)}

def a8625760514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a34361837570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false)}

def a34496579750 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

theorem r42 : RobS (insert first (PHP 5 4)) 2 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099202 a2099210 (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099202 a2099202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099210 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099234 a34496579750 (by decide +kernel) (learned_transport p5_02134 p4_2013 first a137977930394 a34496579750 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099330 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099714 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2107394 a8625760514 (by decide +kernel) (learned_transport p5_12034 p4_2103 first a137977930394 a8625760514 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2131970 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230274 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a137977930394 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623490 a8634567170 (by decide +kernel) (learned_transport p5_21034 p4_1203 first a137977930394 a8634567170 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2099202 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099202 a10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487810 a34504837130 (by decide +kernel) (learned_transport p5_20134 p4_0213 first a137977930394 a34504837130 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35653634 a8625760514 (by decide +kernel) (learned_transport p5_12034 p4_2103 first a137977930394 a8625760514 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136316930 a34496579750 (by decide +kernel) (learned_transport p5_02134 p4_2013 first a137977930394 a34496579750 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538970114 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a2149582850) (by decide +kernel) RUPResearch.KernelBase.r22))
  · exact Or.inl (branch_weaken a2099202 a8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592033794 a8625760514 (by decide +kernel) (learned_transport p5_12034 p4_2103 first a137977930394 a8625760514 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361837570 a34496579750 (by decide +kernel) (learned_transport p5_02134 p4_2013 first a137977930394 a34496579750 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441052674 a137977931930 (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16)))
  · exact Or.inl (branch_weaken a2099202 a549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) r9)

def a551542620288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542620296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542620320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542620800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542622336 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542628480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551542751360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551543144576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551544717440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a688981573760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

theorem r43 : RobS (insert first (PHP 5 4)) 2 (↑a551542620288 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551542620288 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551542620288 a551542620290 (by decide +kernel) r13)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551542620288 a551542620290 ((0,0),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a551542620288 a551542620296 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a551542620290 a551542620296 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551542620288 a551542620320 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a551542620290 a551542620320 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542620800 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551542620290 a551542620800 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551542620288 a551542622336 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a551542620290 a551542622336 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551542620288 a551542628480 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_2013 first a551542620290 a551542628480 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542751360 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a551542620290 a551542751360 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551542620288 a551543144576 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a551542620290 a551543144576 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551542620288 a551544717440 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_2013 first a551542620290 a551544717440 (by decide +kernel) (by decide +kernel) r13))
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551542620288 a551542620288 ((3,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551542620288 a560132554880 ((4,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a551542620288 a585902358656 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a560132554880 a585902358656 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a551542620288 a688981573760 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_2013 first a560132554880 a688981573760 (by decide +kernel) (by decide +kernel) r10))
  · exact Or.inl (branch_weaken a551542620288 a551542620288 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137977929882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978060954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978454170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137986318490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a140125413530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a172337668250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((2,2),false),((3,2),false),((4,1),false),((4,2),false)}

theorem r44 : RobS (insert first (PHP 5 4)) 2 (↑a137977929882 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137977929882 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137977929882 a137977930394 (by decide +kernel) r16)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a137977929882 a137977929882 ((0,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977930394 ((1,0),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a137977929882 a137977931930 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a137977930394 a137977931930 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137977962650 ((1,3),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a137977929882 a137978060954 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a137977930394 a137978060954 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a137977929882 a137978454170 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_1023 first a137977930394 a137978454170 (by decide +kernel) (by decide +kernel) r16))
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a137986318490 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a137977962650 a137986318490 (by decide +kernel) (by decide +kernel) r15))
  · exact Or.inl (branch_weaken a137977929882 a138011484314 ((3,0),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken a137977929882 a138112147610 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a138011484314 a138112147610 (by decide +kernel) (by decide +kernel) r14))
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a140125413530 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 1 (↑a140125413530) (by decide +kernel) (transport p5_03124 p4_3012 a551911719530 a140125413530 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137977929882 a146567864474 ((4,0),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a137977929882 a172337668250 ((4,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a146567864474 a172337668250 (by decide +kernel) (by decide +kernel) r12))
  · exact Or.inl (branch_weaken a137977929882 a137977929882 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137977929882 a687733743770 ((4,3),false) (by decide +kernel) (by decide +kernel) r11)

def a551911719018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,3),false),((4,3),false)}

def a558345748480 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false),((4,3),false)}

def a558345748488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,3),false)}

def a558345748512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false),((4,3),false)}

def a558345748992 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false),((4,3),false)}

def a558345750528 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false),((4,3),false)}

def a558345756672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false),((4,3),false)}

def a558345781248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false),((4,3),false)}

def a558345879552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false),((4,3),false)}

def a558346272768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,3),false)}

def a558347845632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false),((4,3),false)}

def a558354137088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false),((4,3),false)}

def a558479966208 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,3),false)}

def a558882619392 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false),((4,3),false)}

def a560493232128 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,3),false)}

def a661963939872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713099315208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r45 : RobS (insert first (PHP 5 4)) 3 (↑a558345748480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a558345748480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748480 a558345748482 (by decide +kernel) r22)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748480 a558345748482 ((0,0),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a558345748480 a558345748488 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345748512 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748512 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345748608 ((0,3),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken a558345748480 a558345748992 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558345748482 a558345748992 (by decide +kernel) (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a558345748480 a558345750528 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345750528 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345756672 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345756672 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558345781248 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558345748608 a558345781248 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a558345748480 a558345879552 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a558345748482 a558345879552 (by decide +kernel) (by decide +kernel) r22))
  · exact Or.inl (branch_weaken a558345748480 a558346272768 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272768 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_42013 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558347845632 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845632 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_42013 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558354137088 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a558345748608 a558354137088 (by decide +kernel) (by decide +kernel) r21))
  · exact Or.inl (branch_weaken a558345748480 a558379302912 ((3,0),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken a558345748480 a558479966208 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a558882619392 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619392 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a558345748480 a560493232128 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a560493232128) (by decide +kernel) (transport p5_43012 p4_3012 a522 a560493232128 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a558345748480 a558345748480 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748480 a661963939872 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a558345748480 a713099315208 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a558345748480 a558345748480 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false)}

def a42949672960 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false),((4,1),false)}

def a42949672968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,1),false)}

def a42949672992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,0),false),((4,1),false)}

def a42949673088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false),((4,1),false)}

def a42949673472 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false),((4,1),false)}

def a42949675008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false),((4,1),false)}

def a42949681152 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false),((4,1),false)}

def a42949705728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false),((4,1),false)}

def a42949804032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false),((4,1),false)}

def a42950197248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,1),false)}

def a42951770112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false),((4,1),false)}

def a42958061568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false),((4,1),false)}

def a43083890688 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,1),false)}

def a43486543872 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false),((4,1),false)}

def a45097156608 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false),((4,1),false)}

def a457422438528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r46 : RobS (insert first (PHP 5 4)) 3 (↑a42949672960 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a42949672960 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42949672960 a42949672962 (by decide +kernel) r23)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42949672960 a42949672962 ((0,0),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a42949672960 a42949672968 ((0,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a42949672962 a42949672968 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a42949672960 a42949672992 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949672992 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949673088 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949673088 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949673472 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42949672962 a42949673472 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a42949672960 a42949675008 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_1023 first a42949672962 a42949675008 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a42949672960 a42949681152 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949681152 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949705728 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949705728 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_41023 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42949804032 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a42949672962 a42949804032 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a42949672960 a42950197248 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_1023 first a42949672962 a42950197248 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a42949672960 a42951770112 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770112 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_42013 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42958061568 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061568 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_42013 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a42983227392 ((3,0),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a42949672960 a43083890688 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_1023 first a42983227392 a43083890688 (by decide +kernel) (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a42949672960 a43486543872 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543872 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a42949672960 a45097156608 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a45097156608) (by decide +kernel) (transport p5_43012 p4_0132 a8202 a45097156608 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a42949672960 a42949672960 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672960 a42949672960 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672960 a457422438528 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a42949672960 a661963939872 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35)))

def a8623489024 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false)}

def a8623489026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false)}

def a8623489032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false)}

def a8623489056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false)}

def a8623489152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false)}

def a8623489536 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false)}

def a8623491072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false)}

def a8623497216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false)}

def a8623521792 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false)}

def a8623620096 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false)}

def a8623620777 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((4,0),false)}

def a8623663362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8624013312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false)}

def a8625586176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false)}

def a8631877632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false)}

def a8634565122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((4,0),false)}

def a9160359936 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false)}

def a10770972672 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false)}

def a146062442496 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,2),false)}

theorem r47 : RobS (insert first (PHP 5 4)) 3 (↑a8623489024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8623489024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623489024 a8623489026 (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8623489024 a8623489026 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623489032 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623489056 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489056 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_2103 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623489152 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623489536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489536 a8623620777 (by decide +kernel) (learned_transport p5_01234 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623491072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623491072 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623497216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497216 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_2103 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623521792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521792 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_1203 first a137977929882 a8623663362 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623620096 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) (learned_transport p5_02134 p4_1203 first a137977929882 a8623620777 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8624013312 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8625586176 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586176 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_2103 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8631877632 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) (learned_transport p5_20134 p4_1203 first a137977929882 a8634565122 (by decide +kernel) (by decide +kernel) r44)))
  · exact Or.inl (branch_weaken a8623489024 a8623489024 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623489024 a8757706752 ((3,1),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken a8623489024 a9160359936 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8757706752 a9160359936 (by decide +kernel) (by decide +kernel) r20))
  · exact Or.inl (branch_weaken a8623489024 a10770972672 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),false)) (by decide +kernel) 2 (↑a10770972672) (by decide +kernel) (transport p5_34012 p4_0312 a522 a10770972672 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8623489024 a8623489024 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623489024 a42983227392 ((4,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken a8623489024 a146062442496 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a42983227392 a146062442496 (by decide +kernel) (by decide +kernel) r19))
  · exact Or.inl (branch_weaken a8623489024 a558379302912 ((4,3),false) (by decide +kernel) (by decide +kernel) r18)

#print axioms r47

end RUPResearch.KernelDominance4
