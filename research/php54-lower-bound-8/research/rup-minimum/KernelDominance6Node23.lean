import KernelDominance6Node22

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a134217738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false)}

def a134218250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,1),false)}

def a134219786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,1),false)}

def a134225930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,1),false)}

def a134250506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,1),false)}

def a134348810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,1),false)}

def a134742026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,1),false)}

def a136314890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,1),false)}

def a142606346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,1),false)}

theorem r368 : RobS (insert first (PHP 5 4)) 2 (↑a134217738 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217738 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217738 a552045936746 (by decide +kernel) r117)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217738 a134217738 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a134217738 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a552045936746 ((0,2),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a134217738 a138112147610 ((0,3),false) (by decide +kernel) (by decide +kernel) r146)
  · exact Or.inl (branch_weaken a134217738 a134218250 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218250 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134217738 a134219786 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219786 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a134217738 a134225930 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225930 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217738 a134250506 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250506 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134217738 a134348810 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348810 a34504837130 (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a134217738 a134742026 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742026 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134217738 a136314890 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314890 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217738 a142606346 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606346 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134217738 a167772170 ((3,0),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a134217738 a134217738 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217738 a671088650 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088650 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217738 a2281701386 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701386 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134217738 a8724152330 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152330 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217738 a34493956106 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956106 a34494522890 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494483110 a34494522890 (by decide +kernel) (by decide +kernel) r200)))
  · exact Or.inl (branch_weaken a134217738 a137573171210 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217738 a549890031626 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) r117))

def a33554466 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false)}

def a33554978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,0),false)}

def a33556514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,0),false)}

def a33562658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,0),false)}

def a33587234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,0),false)}

def a33685538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,0),false)}

def a34078754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,0),false)}

def a35651618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,0),false)}

def a41943074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,0),false)}

theorem r369 : RobS (insert first (PHP 5 4)) 2 (↑a33554466 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554466 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554466 a551945273450 (by decide +kernel) r118)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554466 a33554466 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554466 a551945273450 ((0,1),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a33554466 a33554466 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554466 a34528037030 ((0,3),false) (by decide +kernel) (by decide +kernel) r150)
  · exact Or.inl (branch_weaken a33554466 a33554978 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554978 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a33554466 a33556514 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556514 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a33554466 a33562658 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562658 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a33587234 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587234 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554466 a33685538 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685538 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a33554466 a34078754 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078754 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a33554466 a35651618 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651618 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a41943074 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943074 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554466 a33554466 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554466 a167772194 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772194 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a33554466 a570425378 ((3,2),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a33554466 a2181038114 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038114 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554466 a8623489058 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489058 a8623663394 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623628969 a8623663394 (by decide +kernel) (by decide +kernel) r201)))
  · exact Or.inl (branch_weaken a33554466 a34393292834 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292834 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a33554466 a137472507938 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507938 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554466 a549789368354 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368354 a551945273450 (by decide +kernel) r118))

def a33554442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false)}

def a33554954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,0),false)}

def a33556490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,0),false)}

def a33562634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false)}

def a33587210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,0),false)}

def a33685514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,0),false)}

def a34078730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,0),false)}

def a35651594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false)}

def a41943050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,0),false)}

theorem r370 : RobS (insert first (PHP 5 4)) 2 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554442 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554442 a551945273450 (by decide +kernel) r118)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a33554442 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a551945273450 ((0,2),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a33554442 a138011484314 ((0,3),false) (by decide +kernel) (by decide +kernel) r149)
  · exact Or.inl (branch_weaken a33554442 a33554954 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554954 a8634565130 (by decide +kernel) r184))
  · exact Or.inl (branch_weaken a33554442 a33556490 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556490 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a33554442 a33562634 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562634 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33554442 a33587210 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587210 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554442 a33685514 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685514 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a33554442 a34078730 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078730 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a33554442 a35651594 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651594 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33554442 a41943050 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943050 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554442 a33554442 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554442 a167772170 ((3,1),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a33554442 a570425354 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33554442 a2181038090 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038090 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a33554442 a8623489034 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489034 a8623663370 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623622825 a8623663370 (by decide +kernel) (by decide +kernel) r202)))
  · exact Or.inl (branch_weaken a33554442 a34393292810 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292810 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a33554442 a137472507914 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33554442 a549789368330 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368330 a551945273450 (by decide +kernel) r118))

def a34361835648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,1),false)}

def a34361835650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,1),false)}

def a34361835680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((4,1),false)}

def a34361836160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((4,1),false)}

def a34361837696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((4,1),false)}

def a34361843840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((4,1),false)}

def a34361868416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((4,1),false)}

def a34361966720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((4,1),false)}

def a34370224256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((4,1),false)}

def a34496053376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,1),false)}

def a42951770240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false),((4,1),false)}

theorem r371 : RobS (insert first (PHP 5 4)) 2 (↑a34361835648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34361835648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34361835648 a34361835650 (by decide +kernel) (cube_mono a34361835650 a172337668250 (by decide +kernel) r130))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34361835648 a34361835650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835650 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835648 a34361835656 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835656 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835648 a34361835680 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361835680 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34361835648 a34361835648 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361835648 a34361836160 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34361868290 a34361836160 (by decide +kernel) (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a34361835648 a34361837696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361837696 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34361835648 a34361843840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361843840 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835648 a34361868416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361868416 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34361835648 a34361966720 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966720 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a34361835648 a34362359936 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362359936 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34361835648 a34361835648 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361835648 a34370224256 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224256 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a34361835648 a34395390080 ((3,0),false) (by decide +kernel) (by decide +kernel) r31)
  · exact Or.inl (branch_weaken a34361835648 a34496053376 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496053376 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34361835648 a34898706560 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898706560 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835648 a36509319296 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509319296 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34361835648 a42951770240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770240 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34361835648 a34361835648 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34361835648 a171800789120 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800789120 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34361835648 a584117649536 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584117649536 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8592031872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false)}

def a8592031880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,0),false)}

def a8592031904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((4,0),false)}

def a8592032384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((4,0),false)}

def a8592033920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((4,0),false)}

def a8592040064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((4,0),false)}

def a8592064640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((4,0),false)}

def a8592556160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((4,0),false)}

def a8600420480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((4,0),false)}

def a8625586304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,0),false)}

theorem r372 : RobS (insert first (PHP 5 4)) 2 (↑a8592031872 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8592031872 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592031872 a8592031874 (by decide +kernel) (cube_mono a8592031874 a146567864474 (by decide +kernel) r131))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592031872 a8592031874 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031874 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031872 a8592031880 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031880 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031872 a8592031904 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031904 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592031872 a8592031872 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031872 a8592032384 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592032384 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592031872 a8592033920 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8592064520 a8592033920 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a8592031872 a8592040064 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592040064 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031872 a8592064640 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592064640 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031872 a8592162944 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162944 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592031872 a8592556160 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556160 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a8592031872 a8592031872 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031872 a8600420480 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420480 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a8592031872 a8625586304 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586304 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592031872 a8726249600 ((3,1),false) (by decide +kernel) (by decide +kernel) r30)
  · exact Or.inl (branch_weaken a8592031872 a9128902784 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902784 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031872 a10739515520 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515520 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031872 a8592031872 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592031872 a42951770240 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951770240 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592031872 a146030985344 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985344 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a8592031872 a558347845760 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347845760 a661963940000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963940000) (by decide +kernel) (transport p5_40123 p4_3012 a551911719530 a661963940000 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a10485888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false)}

def a10485890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((2,3),false)}

def a10485896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((2,3),false)}

def a10486400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((2,3),false)}

def a10487936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((2,3),false)}

def a10494080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((2,3),false)}

def a10518656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false)}

def a44040320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,0),false)}

def a144703616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,1),false)}

theorem r373 : RobS (insert first (PHP 5 4)) 2 (↑a10485888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10485888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10485888 a10485890 (by decide +kernel) (cube_mono a10485890 a137986318490 (by decide +kernel) r158))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10485888 a10485890 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485890 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a10485888 a10485896 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485896 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a10485888 a10485920 ((0,2),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a10485888 a10485888 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485888 a10486400 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10486400 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a10485888 a10487936 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487936 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a10485888 a10494080 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10494080 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a10485888 a10518656 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518656 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10485888 a34504837256 ((2,0),false) (by decide +kernel) (by decide +kernel) r179)
  · exact Or.inl (branch_weaken a10485888 a8634565250 ((2,1),false) (by decide +kernel) (by decide +kernel) r181)
  · exact Or.inl (branch_weaken a10485888 a10485888 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485888 a10485888 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485888 a44040320 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040320 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a10485888 a144703616 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703616 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a10485888 a547356800 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356800 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a10485888 a2157969536 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969536 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a10485888 a8600420480 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420480 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a10485888 a34370224256 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224256 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a10485888 a137449439360 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439360 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a10485888 a549766299776 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299776 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))

def a34368127008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,1),false)}

def a34368127010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((4,1),false)}

def a34368127136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((4,1),false)}

def a34368127520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((4,1),false)}

def a34368129056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((4,1),false)}

def a34368135200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((4,1),false)}

def a34368159776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((4,1),false)}

def a34368258080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((4,1),false)}

def a34370224160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((4,1),false)}

def a34502344736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,1),false)}

def a42958061600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,0),false),((4,1),false)}

theorem r374 : RobS (insert first (PHP 5 4)) 2 (↑a34368127008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34368127008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34368127008 a34368127010 (by decide +kernel) (cube_mono a34368127010 a586271457386 (by decide +kernel) r114))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34368127008 a34368127010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127010 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34368127008 a34368127016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127016 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34368127008 a34368127008 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368127008 a34368127136 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368127136 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368127008 a34368127520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34368135170 a34368127520 (by decide +kernel) (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a34368127008 a34368129056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368129056 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368127008 a34368135200 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368135200 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34368127008 a34368159776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368159776 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34368127008 a34368258080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258080 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a34368127008 a34368651296 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651296 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368127008 a34370224160 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224160 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a34368127008 a34368127008 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368127008 a34401681440 ((3,0),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a34368127008 a34502344736 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502344736 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368127008 a34904997920 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34904997920 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34368127008 a36515610656 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515610656 a586271457386 (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a34368127008 a42958061600 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061600 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34368127008 a34368127008 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368127008 a171807080480 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807080480 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34368127008 a584123940896 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584123940896 a586271457386 (by decide +kernel) r114))

def a8598323232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((4,0),false)}

def a8598323240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((4,0),false)}

def a8598323360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((4,0),false)}

def a8598323744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((4,0),false)}

def a8598325280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((4,0),false)}

def a8598331424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((4,0),false)}

def a8598356000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((4,0),false)}

def a8598847520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((4,0),false)}

def a8600420384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((4,0),false)}

def a8631877664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,0),false)}

theorem r375 : RobS (insert first (PHP 5 4)) 2 (↑a8598323232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8598323232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598323232 a8598323234 (by decide +kernel) (cube_mono a8598323234 a560501653610 (by decide +kernel) r115))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598323232 a8598323234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323234 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8598323232 a8598323240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323240 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8598323232 a8598323232 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323232 a8598323360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323360 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598323232 a8598323744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323744 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598323232 a8598325280 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8598331400 a8598325280 (by decide +kernel) (by decide +kernel) r123))
  · exact Or.inl (branch_weaken a8598323232 a8598331424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598331424 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8598323232 a8598356000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598356000 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8598323232 a8598454304 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454304 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598323232 a8598847520 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847520 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a8598323232 a8600420384 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420384 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a8598323232 a8598323232 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323232 a8631877664 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877664 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598323232 a8732540960 ((3,1),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a8598323232 a9135194144 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135194144 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8598323232 a10745806880 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745806880 a560501653610 (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a8598323232 a8598323232 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598323232 a42958061600 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958061600 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598323232 a146037276704 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037276704 a457422438560 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422438560) (by decide +kernel) (transport p5_40123 p4_2013 a551911719530 a457422438560 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598323232 a558354137120 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354137120 a560501653610 (by decide +kernel) r115))

def a10485792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false)}

def a10485794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((2,3),false)}

def a10485800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((2,3),false)}

def a10486304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,2),false),((2,3),false)}

def a10487840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,2),false),((2,3),false)}

def a10493984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((2,3),false)}

def a10518560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((2,3),false)}

def a44040224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,0),false)}

def a144703520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,1),false)}

theorem r376 : RobS (insert first (PHP 5 4)) 2 (↑a10485792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10485792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10485792 a10485794 (by decide +kernel) (cube_mono a10485794 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10485792 a10485794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485794 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a10485792 a10485800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485800 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a10485792 a10485792 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485792 a10485920 ((0,3),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a10485792 a10486304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10486304 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a10485792 a10487840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10487840 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a10485792 a10493984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10493984 a140033138720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140033138720) (by decide +kernel) (transport p5_32014 p4_3012 a551911719530 a140033138720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10485792 a10518560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10518560 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a10485792 a34504837160 ((2,0),false) (by decide +kernel) (by decide +kernel) r180)
  · exact Or.inl (branch_weaken a10485792 a8634565154 ((2,1),false) (by decide +kernel) (by decide +kernel) r182)
  · exact Or.inl (branch_weaken a10485792 a10485792 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485792 a10485792 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485792 a44040224 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a44040224 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a10485792 a144703520 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a144703520 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a10485792 a547356704 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a547356704 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a10485792 a2157969440 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2157969440 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a10485792 a8600420384 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8600420384 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a10485792 a34370224160 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34370224160 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a10485792 a137449439264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439264 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a10485792 a549766299680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299680 a551913816170 (by decide +kernel) r157))

def a8913024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false)}

def a8913026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((2,3),false)}

def a8915072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((2,3),false)}

def a8921216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((2,3),false)}

def a8945792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false)}

def a42467456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,0),false)}

def a545783936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,2),false)}

def a8598847616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,0),false)}

def a137447866496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,2),false)}

theorem r377 : RobS (insert first (PHP 5 4)) 2 (↑a8913024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8913024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8913024 a8913026 (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) r185))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8913024 a8913026 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913026 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8913024 a8913032 ((0,1),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a8913024 a8913056 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913056 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8913024 a8913024 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a8913536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8913536 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a8913024 a8915072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8915072 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a8913024 a8921216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8921216 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a8913024 a8945792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8945792 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8913024 a137985925280 ((2,0),false) (by decide +kernel) (by decide +kernel) r156)
  · exact Or.inl (branch_weaken a8913024 a8913024 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a8634565250 ((2,2),false) (by decide +kernel) (by decide +kernel) r181)
  · exact Or.inl (branch_weaken a8913024 a8913024 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913024 a42467456 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42467456 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a8913024 a143130752 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a143130752 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8913024 a545783936 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545783936 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a8913024 a2156396672 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156396672 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a8913024 a8598847616 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598847616 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a8913024 a34368651392 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651392 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a8913024 a137447866496 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866496 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a8913024 a549764726912 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726912 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))

def a2621472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false)}

def a2621474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((2,2),false)}

def a2621600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((2,2),false)}

def a2621984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((2,2),false)}

def a2623520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((2,2),false)}

def a2629664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false)}

def a2654240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((2,2),false)}

def a36175904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,0),false)}

def a2150105120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,3),false)}

def a8592556064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((4,0),false)}

def a549758435360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((4,3),false)}

theorem r378 : RobS (insert first (PHP 5 4)) 2 (↑a2621472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2621472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621472 a2621474 (by decide +kernel) (cube_mono a2621474 a34496579750 (by decide +kernel) r187))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621472 a2621474 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621474 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2621472 a2621480 ((0,1),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a2621472 a2621472 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621472 a2621600 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621600 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2621472 a2621984 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621984 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a2621472 a2623520 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2623520 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a2621472 a2629664 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2629664 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621472 a2654240 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2654240 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a2621472 a551910277280 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2621472 a2621472 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621472 a2621472 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621472 a8634565154 ((2,3),false) (by decide +kernel) (by decide +kernel) r182)
  · exact Or.inl (branch_weaken a2621472 a36175904 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36175904 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a2621472 a136839200 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136839200 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2621472 a539492384 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539492384 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a2621472 a2150105120 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2150105120 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2621472 a8592556064 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592556064 a8634565154 (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a2621472 a34362359840 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362359840 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a2621472 a137441574944 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574944 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a2621472 a549758435360 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435360 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8519808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false)}

def a8519816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((2,3),false)}

def a8519840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((2,3),false)}

def a8520320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((2,3),false)}

def a8528000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false)}

def a142737536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,1),false)}

def a545390720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,2),false)}

def a34368258176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,1),false)}

def a137447473280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,2),false)}

theorem r379 : RobS (insert first (PHP 5 4)) 2 (↑a8519808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8519808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519808 a8519810 (by decide +kernel) r57)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519808 a8519810 ((0,0),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a8519808 a8519816 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519816 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8519808 a8519840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8519840 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8519808 a8519808 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a8520320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8520320 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a8519808 a8521856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8521856 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a8519808 a8528000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8528000 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a8519808 a8552576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8552576 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8519808 a8519808 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a137985925280 ((2,1),false) (by decide +kernel) (by decide +kernel) r156)
  · exact Or.inl (branch_weaken a8519808 a34504837256 ((2,2),false) (by decide +kernel) (by decide +kernel) r179)
  · exact Or.inl (branch_weaken a8519808 a8519808 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519808 a42074240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42074240 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8519808 a142737536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a142737536 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a8519808 a545390720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a545390720 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a8519808 a2156003456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2156003456 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a8519808 a8598454400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454400 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8519808 a34368258176 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368258176 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a8519808 a137447473280 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473280 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a8519808 a549764333696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333696 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))

def a2228256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false)}

def a2228264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((2,2),false)}

def a2228384 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((2,2),false)}

def a2228768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((2,2),false)}

def a2230304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((2,2),false)}

def a2236448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false)}

def a2261024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((2,2),false)}

def a136445984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,1),false)}

def a2149711904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,3),false)}

def a34361966624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((4,1),false)}

def a549758042144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((4,3),false)}

theorem r380 : RobS (insert first (PHP 5 4)) 2 (↑a2228256 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2228256 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2228256 a2228258 (by decide +kernel) r58)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2228256 a2228258 ((0,0),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a2228256 a2228264 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228264 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2228256 a2228256 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228256 a2228384 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228384 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2228256 a2228768 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2228768 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a2228256 a2230304 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2230304 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a2228256 a2236448 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2236448 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228256 a2261024 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2261024 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a2228256 a2228256 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228256 a551910277280 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2228256 a2228256 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228256 a34504837160 ((2,3),false) (by decide +kernel) (by decide +kernel) r180)
  · exact Or.inl (branch_weaken a2228256 a35782688 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35782688 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2228256 a136445984 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a136445984 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a2228256 a539099168 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a539099168 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a2228256 a2149711904 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149711904 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2228256 a8592162848 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162848 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a2228256 a34361966624 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34361966624 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a2228256 a137441181728 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181728 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a2228256 a549758042144 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758042144 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137439477888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,2),false)}

def a137439477890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,2),false)}

def a137439477896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,2),false)}

def a137439478400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((4,2),false)}

def a137439479936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((4,2),false)}

def a137439486080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((4,2),false)}

def a137439510656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439608960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a137976348800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,2),false)}

def a146029412480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,2),false)}

theorem r381 : RobS (insert first (PHP 5 4)) 2 (↑a137439477888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439477888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439477888 a137439477890 (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) r161))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439477888 a137439477890 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477890 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477888 a137439477896 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477896 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477888 a137439477920 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477920 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a137439478400 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439510530 a137439478400 (by decide +kernel) (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a137439477888 a137439479936 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439479936 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137439477888 a137439486080 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439486080 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477888 a137439510656 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439510656 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a137439608960 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608960 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a137441575040 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441575040 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477888 a137447866496 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447866496 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a137439477888 a137473032320 ((3,0),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a137439477888 a137573695616 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695616 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137439477888 a137976348800 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348800 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137439477888 a139586961536 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961536 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a146029412480 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029412480 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439477888 a171799216256 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216256 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137439477888 a137439477888 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439477888 a687195291776 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291776 a713099315336 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315336) (by decide +kernel) (transport p5_40123 p4_3021 a551911719530 a713099315336 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549756338208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,3),false)}

def a549756338210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,3),false)}

def a549756338216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,3),false)}

def a549756338720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((4,3),false)}

def a549756340256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((4,3),false)}

def a549756346400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((4,3),false)}

def a549756370976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((4,3),false)}

def a549756469280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((4,3),false)}

def a551903821856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,3),false)}

def a558346272800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,0),false),((4,3),false)}

theorem r382 : RobS (insert first (PHP 5 4)) 2 (↑a549756338208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549756338208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549756338208 a549756338210 (by decide +kernel) (cube_mono a549756338210 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549756338208 a549756338210 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338210 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338208 a549756338216 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338216 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338208 a549756338208 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338208 a549756338336 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338336 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549756338208 a549756338720 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549756346370 a549756338720 (by decide +kernel) (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a549756338208 a549756340256 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756340256 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549756338208 a549756346400 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756346400 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549756338208 a549756370976 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756370976 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338208 a549756469280 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756469280 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a549756338208 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549756338208 a549758435360 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549758435360 a551910277280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551910277280) (by decide +kernel) (transport p5_20134 p4_2013 a551911719530 a551910277280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a549764726816 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726816 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338208 a549789892640 ((3,0),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a549756338208 a549890555936 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555936 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549756338208 a550293209120 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209120 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549756338208 a551903821856 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903821856 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549756338208 a558346272800 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346272800 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a584116076576 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116076576 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549756338208 a687195291680 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687195291680 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549756338208 a549756338208 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439084672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,2),false)}

def a137439084674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,2),false)}

def a137439084680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,2),false)}

def a137439085184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((4,2),false)}

def a137439086720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((4,2),false)}

def a137439092864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((4,2),false)}

def a137439117440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((4,2),false)}

def a137975955584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,2),false)}

def a171798823040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,1),false),((4,2),false)}

theorem r383 : RobS (insert first (PHP 5 4)) 2 (↑a137439084672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137439084672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439084672 a137439084674 (by decide +kernel) (cube_mono a137439084674 a137978060954 (by decide +kernel) r164))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439084672 a137439084674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084674 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084672 a137439084680 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084680 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084672 a137439084704 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084704 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137439084672 a137439084672 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084672 a137439085184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439085184 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137439084672 a137439086720 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137439117320 a137439086720 (by decide +kernel) (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137439084672 a137439092864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439092864 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084672 a137439117440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439117440 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084672 a137439084672 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084672 a137439608960 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439608960 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a137439084672 a137441181824 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181824 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084672 a137447473280 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137447473280 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a137439084672 a137472639104 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472639104 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137439084672 a137573302400 ((3,1),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a137439084672 a137975955584 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955584 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137439084672 a139586568320 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568320 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137439084672 a146029019264 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019264 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137439084672 a171798823040 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171798823040 a725883159170 (by decide +kernel) r132))
  · exact Or.inl (branch_weaken a137439084672 a137439084672 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439084672 a687194898560 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194898560 a725883159170 (by decide +kernel) r132))

#print axioms r383

end RUPResearch.KernelDominance6
