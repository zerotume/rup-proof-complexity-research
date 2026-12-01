import KernelDominance6Node15

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a34362359808 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,1),false)}

def a34362359810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((4,1),false)}

def a34362359816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,1),false)}

def a34362359840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((4,1),false)}

def a34362359936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((4,1),false)}

def a34362360320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((4,1),false)}

def a34362361856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((4,1),false)}

def a34362368000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((4,1),false)}

def a34362392576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((4,1),false)}

def a34395914240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((4,1),false)}

def a34496577536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a34496620040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

def a34899230720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,1),false)}

def a36509843456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,1),false)}

theorem r256 : RobS (insert first (PHP 5 4)) 2 (↑a34362359808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34362359808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34362359808 a34362359810 (by decide +kernel) (cube_mono a34362359810 a34496579750 (by decide +kernel) r187))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34362359808 a34362359810 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362359810 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34362359808 a34362359816 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362359816 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a34362359808 a34362359840 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362359840 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34362359808 a34362359936 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362359936 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34362359808 a34362360320 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362360320 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a34362359808 a34362361856 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362361856 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34362359808 a34362368000 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362368000 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a34362359808 a34362392576 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34362392576 a34496620040 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34496579750 a34496620040 (by decide +kernel) (by decide +kernel) r187)))
  · exact Or.inl (branch_weaken a34362359808 a586270015616 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34362359808 a34362359808 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34362359808 a34362359808 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34362359808 a42994303490 ((2,3),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a34362359808 a34395914240 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395914240 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34362359808 a34496577536 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496577536 a34496579750 (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a34362359808 a34899230720 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34899230720 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34362359808 a36509843456 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509843456 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34362359808 a42952294400 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42952294400 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34362359808 a34362359808 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34362359808 a171801313280 ((4,2),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a34362359808 a584118173696 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584118173696 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8592162816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,0),false)}

def a8592162818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592162824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592162848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592162944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592163328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592164864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592171008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592195584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((4,0),false)}

def a8625717248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8625760514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),false)}

def a8726380544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,0),false)}

def a9129033728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,0),false)}

def a10739646464 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false),((4,0),false)}

theorem r257 : RobS (insert first (PHP 5 4)) 2 (↑a8592162816 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8592162816 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592162816 a8592162818 (by decide +kernel) (cube_mono a8592162818 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592162816 a8592162818 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162818 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a8592162816 a8592162824 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162824 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592162816 a8592162848 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162848 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592162816 a8592162944 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162944 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592162816 a8592163328 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592163328 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592162816 a8592164864 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592164864 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a8592162816 a8592171008 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592171008 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a8592162816 a8592195584 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592195584 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r189)))
  · exact Or.inl (branch_weaken a8592162816 a8592162816 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592162816 a560500211840 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8592162816 a8592162816 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592162816 a43094771720 ((2,3),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a8592162816 a8625717248 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625717248 a8625717929 (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8592162816 a8726380544 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726380544 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8592162816 a9129033728 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9129033728 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592162816 a10739646464 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739646464 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592162816 a8592162816 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592162816 a42951901184 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951901184 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8592162816 a146031116288 ((4,2),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a8592162816 a558347976704 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347976704 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34360393728 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,1),false)}

def a34360393730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,1),false)}

def a34360393736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,1),false)}

def a34360393760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((4,1),false)}

def a34360393856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,1),false)}

def a34360394240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((4,1),false)}

def a34360395776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((4,1),false)}

def a34360401920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((4,1),false)}

def a34360426496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((4,1),false)}

def a34393948160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,1),false)}

def a34494611456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a34494653960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

def a34897264640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false),((4,1),false)}

def a36507877376 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,1),false)}

theorem r258 : RobS (insert first (PHP 5 4)) 2 (↑a34360393728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34360393728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34360393728 a34360393730 (by decide +kernel) (cube_mono a34360393730 a34494613670 (by decide +kernel) r188))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34360393728 a34360393730 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360393730 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34360393728 a34360393736 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360393736 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a34360393728 a34360393760 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360393760 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34360393728 a34360393856 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360393856 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34360393728 a34360394240 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360394240 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a34360393728 a34360395776 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360395776 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34360393728 a34360401920 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360401920 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a34360393728 a34360426496 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34360426496 a34494653960 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494613670 a34494653960 (by decide +kernel) (by decide +kernel) r188)))
  · exact Or.inl (branch_weaken a34360393728 a34360393728 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34360393728 a34360393728 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34360393728 a586270015616 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a34360393728 a172345663520 ((2,3),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a34360393728 a34393948160 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393948160 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a34360393728 a34494611456 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494611456 a34494613670 (by decide +kernel) r188))
  · exact Or.inl (branch_weaken a34360393728 a34897264640 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897264640 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34360393728 a36507877376 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507877376 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34360393728 a42950328320 ((4,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a34360393728 a34360393728 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34360393728 a171799347200 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799347200 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34360393728 a584116207616 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116207616 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8590589952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false)}

def a8590589954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590589960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590589984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590590080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590590464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590592000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590598144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590622720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a8624144384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8624187650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((4,0),false)}

def a8724807680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((4,0),false)}

def a9127460864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a10738073600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,0),false)}

theorem r259 : RobS (insert first (PHP 5 4)) 2 (↑a8590589952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590589952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590589952 a8590589954 (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590589952 a8590589954 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a8590589952 a8590589960 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589960 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590589952 a8590589984 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589984 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590589952 a8590590080 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590080 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590589952 a8590590464 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590464 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590589952 a8590592000 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590592000 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a8590589952 a8590598144 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590598144 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a8590589952 a8590622720 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590622720 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r190)))
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a560500211840 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8590589952 a146575859744 ((2,3),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a8590589952 a8624144384 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624144384 a8624145065 (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a8590589952 a8724807680 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724807680 a713099446280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590589952 a9127460864 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127460864 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8590589952 a10738073600 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10738073600 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a42950328320 ((4,1),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a8590589952 a146029543424 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029543424 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8590589952 a558346403840 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346403840 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a36509319168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,1),false)}

def a36509319176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509319200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509319296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509319680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509321216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509327360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509351936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509450240 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false),((4,1),false)}

def a36517707776 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,1),false)}

def a36542873600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false),((4,1),false)}

def a37046190080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,1),false)}

def a45099253760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r260 : RobS (insert first (PHP 5 4)) 2 (↑a36509319168 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a36509319168 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36509319168 a36509319170 (by decide +kernel) r45)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36509319168 a36509319170 ((0,0),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a36509319168 a36509319176 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509319176 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36509319168 a36509319200 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509319200 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36509319168 a36509319296 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509319296 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36509319168 a36509319680 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36509319170 a36509319680 (by decide +kernel) (by decide +kernel) r45))
  · exact Or.inl (branch_weaken a36509319168 a36509321216 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509321216 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36509319168 a36509327360 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509327360 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34102 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36509319168 a36509351936 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509351936 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24103 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36509319168 a36509450240 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509450240 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36509319168 a36509843456 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509843456 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36509319168 a36509319168 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36509319168 a36517707776 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36517707776 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36509319168 a36542873600 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36542873600 a37147379720 (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a36509319168 a36643536896 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36643536896 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36509319168 a37046190080 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37046190080 a37147379720 (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a36509319168 a36509319168 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36509319168 a45099253760 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a45099253760 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36509319168 a36509319168 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36509319168 a173948272640 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a173948272640 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36509319168 a586265133056 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586265133056 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a10739515392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,0),false)}

def a10739515394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739517440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739523584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739548160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10740039680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10747904000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,0),false)}

def a10873733120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a11276386304 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r261 : RobS (insert first (PHP 5 4)) 2 (↑a10739515392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10739515392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10739515392 a10739515394 (by decide +kernel) (cube_mono a10739515394 a10782048770 (by decide +kernel) r110))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10739515392 a10739515394 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515394 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10739515392 a10739515400 ((0,1),false) (by decide +kernel) (by decide +kernel) r44)
  · exact Or.inl (branch_weaken a10739515392 a10739515424 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515424 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739515520 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515520 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739515904 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515904 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10739515392 a10739517440 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10739515400 a10739517440 (by decide +kernel) (by decide +kernel) r44))
  · exact Or.inl (branch_weaken a10739515392 a10739523584 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739523584 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34102 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739548160 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739548160 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24103 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739646464 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739646464 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10740039680 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10740039680 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739515392 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515392 a10747904000 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10747904000 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10739515392 a10773069824 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10773069824 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10739515392 a10873733120 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10873733120 a11427512834 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a10739515392 a11276386304 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11276386304 a11427512834 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a10739515392 a10739515392 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515392 a10739515392 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515392 a45099253760 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a45099253760 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a148178468864 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148178468864 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a560495329280 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560495329280 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2686451712 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false)}

def a2686451714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686451720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686451744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686451840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686452224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686453760 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686459904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686484480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686582784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((3,3),false)}

def a2686976000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((3,3),false)}

theorem r262 : RobS (insert first (PHP 5 4)) 2 (↑a2686451712 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2686451712 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2686451712 a2686451714 (by decide +kernel) (cube_mono a2686451714 a140125413530 (by decide +kernel) r135))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2686451712 a2686451714 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451714 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2686451712 a2686451720 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451720 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2686451712 a2686451744 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451744 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a2686451712 a2686451840 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686451840 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2686451712 a2686452224 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686452224 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a2686451712 a2686453760 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686453760 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a2686451712 a2686459904 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686459904 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2686451712 a2686484480 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686484480 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a2686451712 a2686582784 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686582784 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2686451712 a2686976000 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2686976000 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2686451712 a2686451712 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2686451712 a2694840320 ((2,3),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken a2686451712 a37147379720 ((3,0),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a2686451712 a11427512834 ((3,1),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a2686451712 a2686451712 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2686451712 a2686451712 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2686451712 a11276386304 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a11276386304 a11427512834 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a2686451712 a37046190080 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a37046190080 a37147379720 (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a2686451712 a140125405184 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140125405184 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a2686451712 a552442265600 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552442265600 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a2282225664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false)}

def a2282225666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282225672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282225696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282225792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282226176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282227712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282233856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282258432 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,1),false),((3,3),false)}

def a2282356736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((3,3),false)}

def a2284322816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((3,3),false)}

def a10872160256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,0),false)}

def a139721179136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,2),false)}

theorem r263 : RobS (insert first (PHP 5 4)) 2 (↑a2282225664 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2282225664 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2282225664 a2282225666 (by decide +kernel) (cube_mono a2282225666 a36641966246 (by decide +kernel) r144))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2282225664 a2282225666 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225666 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2282225664 a2282225672 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225672 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2282225664 a2282225696 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225696 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2282225664 a2282225792 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282225792 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2282225664 a2282226176 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282226176 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2282225664 a2282227712 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282227712 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2282225664 a2282233856 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282233856 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2282225664 a2282258432 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282258432 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a2282225664 a2282356736 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2282356736 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2282225664 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2282225664 a2284322816 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2284322816 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a2290614272 ((2,3),false) (by decide +kernel) (by decide +kernel) r13)
  · exact Or.inl (branch_weaken a2282225664 a140025274400 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a2282225664 a2282225664 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2282225664 a11425939970 ((3,2),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a2282225664 a2282225664 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2282225664 a10872160256 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10872160256 a11425939970 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a2282225664 a36641964032 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641964032 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a2282225664 a139721179136 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139721179136 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a2282225664 a552038039552 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552038039552 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a673185792 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false)}

def a673185794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,2),false)}

def a673185800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673185824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,1),false),((3,2),false)}

def a673185920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((3,2),false)}

def a673186304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,1),false),((3,2),false)}

def a673187840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,1),false),((3,2),false)}

def a673193984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,1),false),((3,2),false)}

def a673218560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,1),false),((3,2),false)}

def a673316864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((3,2),false)}

def a681574400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((3,2),false)}

def a9263120384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,0),false)}

def a550428999680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,3),false)}

theorem r264 : RobS (insert first (PHP 5 4)) 2 (↑a673185792 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a673185792 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a673185792 a673185794 (by decide +kernel) (cube_mono a673185794 a138112147610 (by decide +kernel) r146))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a673185792 a673185794 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185794 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a673185792 a673185800 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185800 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a673185792 a673185824 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185824 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a673185792 a673185920 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a673185920 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a673185792 a673186304 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a673186304 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a673185792 a673187840 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a673187840 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a673185792 a673193984 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a673193984 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a673185792 a673218560 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a673218560 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a673185792 a673316864 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a673316864 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a673185792 a673710080 ((2,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a673185792 a673185792 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673185792 a681574400 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a681574400 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a673185792 a551544717440 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a673185792 a673185792 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673185792 a673185792 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a673185792 a11427512834 ((3,3),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a673185792 a9263120384 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9263120384 a11427512834 (by decide +kernel) r108))
  · exact Or.inl (branch_weaken a673185792 a35032924160 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35032924160 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a673185792 a138112139264 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138112139264 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a673185792 a550428999680 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550428999680 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a671612928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false)}

def a671612930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,2),false)}

def a671612936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,1),false),((3,2),false)}

def a671612960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((3,2),false)}

def a671613056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((3,2),false)}

def a671613440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,1),false),((3,2),false)}

def a671614976 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,1),false),((3,2),false)}

def a671621120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,1),false),((3,2),false)}

def a671645696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,1),false),((3,2),false)}

def a671744000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,1),false),((3,2),false)}

def a680001536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261547520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,0),false)}

def a550427426816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,3),false)}

theorem r265 : RobS (insert first (PHP 5 4)) 2 (↑a671612928 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a671612928 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671612928 a671612930 (by decide +kernel) (cube_mono a671612930 a35031353510 (by decide +kernel) r147))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671612928 a671612930 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612930 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671612928 a671612936 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612936 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a671612928 a671612960 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671612960 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671612928 a671613056 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671613056 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671612928 a671613440 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671613440 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a671612928 a671614976 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671614976 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671612928 a671621120 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671621120 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a671612928 a671645696 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671645696 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a671612928 a671744000 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671744000 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a671612928 a671612928 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671612928 a673710080 ((2,2),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken a671612928 a680001536 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a680001536 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a671612928 a551543144576 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a671612928 a671612928 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671612928 a671612928 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671612928 a11425939970 ((3,3),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a671612928 a9261547520 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261547520 a11425939970 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a671612928 a35031351296 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35031351296 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a671612928 a138110566400 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110566400 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a671612928 a550427426816 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550427426816 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a572522496 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false)}

def a572522498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572522504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,2),false)}

def a572522528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,0),false),((3,2),false)}

def a572522624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,2),false)}

def a572523008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572524544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,0),false),((3,2),false)}

def a572530688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,0),false),((3,2),false)}

def a572555264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,0),false),((3,2),false)}

def a573046784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((3,2),false)}

def a580911104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((3,2),false)}

def a34932260864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,1),false)}

def a550328336384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,3),false)}

theorem r266 : RobS (insert first (PHP 5 4)) 2 (↑a572522496 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a572522496 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a572522496 a572522498 (by decide +kernel) (cube_mono a572522498 a138011484314 (by decide +kernel) r149))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a572522496 a572522498 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522498 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a572522496 a572522504 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522504 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a572522496 a572522528 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522528 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a572522496 a572522624 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522624 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a572522496 a572523008 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a572523008 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a572522496 a572524544 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a572524544 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a572522496 a572530688 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572530688 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a572522496 a572555264 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a572555264 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a572522496 a572653568 ((2,0),false) (by decide +kernel) (by decide +kernel) r16)
  · exact Or.inl (branch_weaken a572522496 a573046784 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a573046784 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a572522496 a572522496 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572522496 a580911104 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a580911104 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a572522496 a572522496 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572522496 a551544717440 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a572522496 a572522496 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572522496 a37147379720 ((3,3),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a572522496 a9162457088 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9162457088 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a572522496 a34932260864 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34932260864 a37147379720 (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a572522496 a138011475968 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138011475968 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a572522496 a550328336384 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550328336384 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a168296448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false)}

def a168296450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168296456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a168296480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,1),false)}

def a168296576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,1),false)}

def a168296960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168298496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a168304640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false),((3,1),false)}

def a168329216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false),((3,1),false)}

def a170393600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176685056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a137607249920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549924110336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r267 : RobS (insert first (PHP 5 4)) 2 (↑a168296448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a168296448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a168296448 a168296450 (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) r150))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a168296448 a168296450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a168296448 a168296456 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296456 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a168296448 a168296480 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296480 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a168296448 a168296576 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296576 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a168296448 a168296960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296960 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a168296448 a168298496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168298496 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a168296448 a168304640 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a168304640 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a168296448 a168329216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a168329216 a34528077320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34528037030 a34528077320 (by decide +kernel) (by decide +kernel) r150)))
  · exact Or.inl (branch_weaken a168296448 a168427520 ((2,0),false) (by decide +kernel) (by decide +kernel) r17)
  · exact Or.inl (branch_weaken a168296448 a168296448 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a170393600 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a170393600 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a168296448 a176685056 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176685056 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a168296448 a168296448 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a168296448 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168296448 a551543144576 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a168296448 a140025274400 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a168296448 a8758231040 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8758231040 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a168296448 a34528034816 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34528034816 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a168296448 a137607249920 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137607249920 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a168296448 a549924110336 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549924110336 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a139586961408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,2),false)}

def a139586961416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586963456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586969600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586994176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139587092480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139595350016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620515840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a148176896000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r268 : RobS (insert first (PHP 5 4)) 2 (↑a139586961408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586961408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586961408 a139586961410 (by decide +kernel) r49)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586961408 a139586961410 ((0,0),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a139586961408 a139586961416 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961416 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a139586961408 a139586961440 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961440 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586961408 a139586961536 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961536 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586961920 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586961410 a139586961920 (by decide +kernel) (by decide +kernel) r49))
  · exact Or.inl (branch_weaken a139586961408 a139586963456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586963456 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a139586961408 a139586969600 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586969600 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586961408 a139586994176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586994176 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24103 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139587092480 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139587092480 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a139589058560 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139589058560 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139595350016 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139595350016 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586961408 a139620515840 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620515840 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139721179136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139721179136 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a140123832320 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123832320 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a148176896000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176896000 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a173946699776 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946699776 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a689342775296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342775296 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a139586568192 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,2),false)}

def a139586568194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568704 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586570240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586576384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586600960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139594956800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620122624 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720785920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a173946306560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r269 : RobS (insert first (PHP 5 4)) 2 (↑a139586568192 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586568192 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586568192 a139586568194 (by decide +kernel) (cube_mono a139586568194 a148864369154 (by decide +kernel) r84))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586568192 a139586568194 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568194 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a139586568192 a139586568200 ((0,1),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a139586568192 a139586568224 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568224 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586568192 a139586568320 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568320 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139586568704 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586568704 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a139586568192 a139586570240 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586568200 a139586570240 (by decide +kernel) (by decide +kernel) r48))
  · exact Or.inl (branch_weaken a139586568192 a139586576384 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586576384 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586568192 a139586600960 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586600960 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24103 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139586568192 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568192 a139587092480 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139587092480 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139588665344 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588665344 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139594956800 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139594956800 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586568192 a139620122624 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620122624 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139720785920 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720785920 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a140123439104 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123439104 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a139586568192 a139586568192 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568192 a148176502784 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176502784 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a173946306560 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946306560 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586568192 a139586568192 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568192 a689342382080 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342382080 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a10737942528 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false)}

def a10737942530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737943040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737944576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737950720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737975296 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false),((4,0),false)}

def a10746331136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,0),false)}

def a11274813440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r270 : RobS (insert first (PHP 5 4)) 2 (↑a10737942528 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10737942528 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737942528 a10737942530 (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r110))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737942528 a10737942530 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942530 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10737942528 a10737942536 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942536 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10737942528 a10737942560 ((0,2),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a10737942528 a10737942656 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737942656 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10737943040 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737943040 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10737942528 a10737944576 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737944576 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10737942528 a10737950720 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10737942560 a10737950720 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a10737942528 a10737975296 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737975296 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24103 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10738073600 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10738073600 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a10740039680 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10740039680 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a10746331136 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10746331136 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10737942528 a10771496960 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771496960 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10737942528 a10872160256 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10872160256 a11425939970 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a10737942528 a11274813440 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274813440 a11425939970 (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a10737942528 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942528 a45097680896 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097680896 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a148176896000 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176896000 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10737942528 a560493756416 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493756416 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a36507353088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,1),false)}

def a36507353090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507353096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507353216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507353600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507355136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507361280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507385856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((3,3),false),((4,1),false)}

def a36515741696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,1),false)}

def a36540907520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,1),false)}

def a37044224000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false),((4,1),false)}

theorem r271 : RobS (insert first (PHP 5 4)) 2 (↑a36507353088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a36507353088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36507353088 a36507353090 (by decide +kernel) (cube_mono a36507353090 a45785154050 (by decide +kernel) r85))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36507353088 a36507353090 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507353090 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a36507353088 a36507353096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507353096 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36507353088 a36507353120 ((0,2),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a36507353088 a36507353216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507353216 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507353088 a36507353600 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507353600 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a36507353088 a36507355136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507355136 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36507353088 a36507361280 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36507353120 a36507361280 (by decide +kernel) (by decide +kernel) r43))
  · exact Or.inl (branch_weaken a36507353088 a36507385856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507385856 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24103 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507353088 a36507353088 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507353088 a36507877376 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36507877376 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507353088 a36509450240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36509450240 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507353088 a36515741696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36515741696 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36507353088 a36540907520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540907520 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a36507353088 a36641570816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641570816 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36507353088 a37044224000 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044224000 a37145413640 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a36507353088 a36507353088 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507353088 a45097287680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097287680 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507353088 a36507353088 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507353088 a173946306560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946306560 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36507353088 a586263166976 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263166976 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r271

end RUPResearch.KernelDominance6
