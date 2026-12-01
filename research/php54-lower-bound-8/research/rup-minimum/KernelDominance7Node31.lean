import KernelDominance7Node30

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8388610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false)}

def a8389122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false)}

def a8421378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false)}

def a34368126978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((4,1),false)}

theorem r496 : RobS (insert first (PHP 5 4)) 3 (↑a8388610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8388610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388610 a8388618 (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388610 a8388610 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388610 a8388618 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388618 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388610 a8388642 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8388642 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388610 a8388738 ((0,3),false) (by decide +kernel) (by decide +kernel) r318)
  · exact Or.inl (branch_weaken a8388610 a8389122 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389122 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8388610 a8390658 ((1,1),false) (by decide +kernel) (by decide +kernel) r378)
  · exact Or.inl (branch_weaken a8388610 a8396802 ((1,2),false) (by decide +kernel) (by decide +kernel) r385)
  · exact Or.inl (branch_weaken a8388610 a8421378 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421378 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388610 a8519682 ((2,0),false) (by decide +kernel) (by decide +kernel) r310)
  · exact Or.inl (branch_weaken a8388610 a8912898 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8912898 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8388610 a10485762 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8388610 a8388610 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388610 a41943042 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8388610 a142606338 ((3,1),false) (by decide +kernel) (by decide +kernel) r306)
  · exact Or.inl (branch_weaken a8388610 a545259522 ((3,2),false) (by decide +kernel) (by decide +kernel) r308)
  · exact Or.inl (branch_weaken a8388610 a2155872258 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a8388610 a8598323202 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8388610 a34368126978 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34368126978) (by decide +kernel) (transport p5_04213 p4_0132 a2099202 a34368126978 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8388610 a137447342082 ((4,2),false) (by decide +kernel) (by decide +kernel) r337)
  · exact Or.inl (branch_weaken a8388610 a549764202498 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r390))

def a2097154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false)}

def a2097666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false)}

def a2105346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false)}

def a34361835522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,1),false)}

theorem r497 : RobS (insert first (PHP 5 4)) 3 (↑a2097154 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2097154 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097154 a2097162 (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097154 a2097154 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097154 a2097162 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097162 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097154 a2097186 ((0,2),false) (by decide +kernel) (by decide +kernel) r320)
  · exact Or.inl (branch_weaken a2097154 a2097282 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097282 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097154 a2097666 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097666 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2097154 a2099202 ((1,1),false) (by decide +kernel) (by decide +kernel) r379)
  · exact Or.inl (branch_weaken a2097154 a2105346 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105346 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097154 a2129922 ((1,3),false) (by decide +kernel) (by decide +kernel) r384)
  · exact Or.inl (branch_weaken a2097154 a2228226 ((2,0),false) (by decide +kernel) (by decide +kernel) r311)
  · exact Or.inl (branch_weaken a2097154 a2621442 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2621442 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2097154 a2097154 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097154 a10485762 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10485762 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2097154 a35651586 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2097154 a136314882 ((3,1),false) (by decide +kernel) (by decide +kernel) r312)
  · exact Or.inl (branch_weaken a2097154 a538968066 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968066 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097154 a2149580802 ((3,3),false) (by decide +kernel) (by decide +kernel) r313)
  · exact Or.inl (branch_weaken a2097154 a8592031746 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a2097154 a34361835522 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34361835522) (by decide +kernel) (transport p5_04213 p4_0123 a2099202 a34361835522 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2097154 a137441050626 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050626 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a2097154 a549757911042 ((4,3),false) (by decide +kernel) (by decide +kernel) r338)

def a32896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false)}

def a33408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,3),false)}

def a34944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((1,3),false)}

def a41088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((1,3),false)}

def a34359771264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((4,1),false)}

theorem r498 : RobS (insert first (PHP 5 4)) 3 (↑a32896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32896 a32898 (by decide +kernel) r344)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32896 a32898 ((0,0),false) (by decide +kernel) (by decide +kernel) r344)
  · exact Or.inl (branch_weaken a32896 a32904 ((0,1),false) (by decide +kernel) (by decide +kernel) r343)
  · exact Or.inl (branch_weaken a32896 a32928 ((0,2),false) (by decide +kernel) (by decide +kernel) r342)
  · exact Or.inl (branch_weaken a32896 a32896 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32896 a33408 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32898 a33408 (by decide +kernel) (by decide +kernel) r344))
  · exact Or.inl (branch_weaken a32896 a34944 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32904 a34944 (by decide +kernel) (by decide +kernel) r343))
  · exact Or.inl (branch_weaken a32896 a41088 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32928 a41088 (by decide +kernel) (by decide +kernel) r342))
  · exact Or.inl (branch_weaken a32896 a32896 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32896 a163968 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163968 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a557184 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557184 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a2130048 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2130048 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a8421504 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421504 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a33587328 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587328 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a134250624 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250624 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a536903808 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903808 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a2147516544 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516544 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a8589967488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967488 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a34359771264 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359771264) (by decide +kernel) (transport p5_01423 p4_3102 a524802 a34359771264 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a32896 a137438986368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986368 a457422438528 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a457422438528) (by decide +kernel) (transport p5_40123 p4_0123 a551911719018 a457422438528 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32896 a549755846784 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846784 a551910277248 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 2 (↑a551910277248) (by decide +kernel) (transport p5_20134 p4_0123 a551911719018 a551910277248 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a32800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false)}

def a33312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false)}

def a34848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false)}

def a40992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false)}

def a34359771168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((4,1),false)}

theorem r499 : RobS (insert first (PHP 5 4)) 3 (↑a32800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32800 a32802 (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32800 a32802 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32800 a32808 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32800 a32800 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32800 a32928 ((0,3),false) (by decide +kernel) (by decide +kernel) r342)
  · exact Or.inl (branch_weaken a32800 a33312 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33312 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a32800 a34848 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34848 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a32800 a40992 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8352 a40992 (by decide +kernel) (by decide +kernel) r354))
  · exact Or.inl (branch_weaken a32800 a32800 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32800 a163872 ((2,0),false) (by decide +kernel) (by decide +kernel) r383)
  · exact Or.inl (branch_weaken a32800 a557088 ((2,1),false) (by decide +kernel) (by decide +kernel) r380)
  · exact Or.inl (branch_weaken a32800 a2129952 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2129952 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a32800 a8421408 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421408 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32800 a33587232 ((3,0),false) (by decide +kernel) (by decide +kernel) r352)
  · exact Or.inl (branch_weaken a32800 a134250528 ((3,1),false) (by decide +kernel) (by decide +kernel) r350)
  · exact Or.inl (branch_weaken a32800 a536903712 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903712 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a32800 a2147516448 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516448 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32800 a8589967392 ((4,0),false) (by decide +kernel) (by decide +kernel) r341)
  · exact Or.inl (branch_weaken a32800 a34359771168 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359771168) (by decide +kernel) (transport p5_40123 p4_1230 a2099202 a34359771168 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a32800 a137438986272 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438986272 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a32800 a549755846688 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846688 a551911719018 (by decide +kernel) r390))

def a32776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false)}

def a33288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false)}

def a34824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false)}

def a40968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false)}

def a34359771144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,1),false)}

theorem r500 : RobS (insert first (PHP 5 4)) 3 (↑a32776 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32776 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32776 a32778 (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32776 a32778 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32776 a32776 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32776 a32808 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a32808 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32776 a32904 ((0,3),false) (by decide +kernel) (by decide +kernel) r343)
  · exact Or.inl (branch_weaken a32776 a33288 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33288 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32776 a34824 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2184 a34824 (by decide +kernel) (by decide +kernel) r360))
  · exact Or.inl (branch_weaken a32776 a40968 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a40968 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32776 a32776 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32776 a163848 ((2,0),false) (by decide +kernel) (by decide +kernel) r376)
  · exact Or.inl (branch_weaken a32776 a557064 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a557064 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32776 a2129928 ((2,2),false) (by decide +kernel) (by decide +kernel) r374)
  · exact Or.inl (branch_weaken a32776 a8421384 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421384 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32776 a33587208 ((3,0),false) (by decide +kernel) (by decide +kernel) r349)
  · exact Or.inl (branch_weaken a32776 a134250504 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250504 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a32776 a536903688 ((3,2),false) (by decide +kernel) (by decide +kernel) r348)
  · exact Or.inl (branch_weaken a32776 a2147516424 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516424 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32776 a8589967368 ((4,0),false) (by decide +kernel) (by decide +kernel) r347)
  · exact Or.inl (branch_weaken a32776 a34359771144 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359771144) (by decide +kernel) (transport p5_04123 p4_1302 a524802 a34359771144 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a32776 a137438986248 ((4,2),false) (by decide +kernel) (by decide +kernel) r345)
  · exact Or.inl (branch_weaken a32776 a549755846664 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846664 a551911719018 (by decide +kernel) r390))

def a32770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false)}

def a33282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false)}

def a34818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false)}

def a40962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false)}

def a34359771138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,1),false)}

theorem r501 : RobS (insert first (PHP 5 4)) 3 (↑a32770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32770 a32778 (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32770 a32770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32770 a32778 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32770 a32802 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32770 a32898 ((0,3),false) (by decide +kernel) (by decide +kernel) r344)
  · exact Or.inl (branch_weaken a32770 a33282 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a642 a33282 (by decide +kernel) (by decide +kernel) r363))
  · exact Or.inl (branch_weaken a32770 a34818 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a32770 a40962 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a40962 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a32770 a32770 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32770 a163842 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163842 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a32770 a557058 ((2,1),false) (by decide +kernel) (by decide +kernel) r381)
  · exact Or.inl (branch_weaken a32770 a2129922 ((2,2),false) (by decide +kernel) (by decide +kernel) r384)
  · exact Or.inl (branch_weaken a32770 a8421378 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421378 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32770 a33587202 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a32770 a134250498 ((3,1),false) (by decide +kernel) (by decide +kernel) r351)
  · exact Or.inl (branch_weaken a32770 a536903682 ((3,2),false) (by decide +kernel) (by decide +kernel) r353)
  · exact Or.inl (branch_weaken a32770 a2147516418 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516418 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a32770 a8589967362 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967362 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a32770 a34359771138 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359771138) (by decide +kernel) (transport p5_04123 p4_0132 a2099202 a34359771138 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a32770 a137438986242 ((4,2),false) (by decide +kernel) (by decide +kernel) r346)
  · exact Or.inl (branch_weaken a32770 a549755846658 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846658 a551911719018 (by decide +kernel) r390))

def a8224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false)}

def a8736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false)}

def a10272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false)}

def a34359746592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((4,1),false)}

theorem r502 : RobS (insert first (PHP 5 4)) 3 (↑a8224 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8224 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8224 a8226 (by decide +kernel) r356)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8224 a8226 ((0,0),false) (by decide +kernel) (by decide +kernel) r356)
  · exact Or.inl (branch_weaken a8224 a8232 ((0,1),false) (by decide +kernel) (by decide +kernel) r355)
  · exact Or.inl (branch_weaken a8224 a8224 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8224 a8352 ((0,3),false) (by decide +kernel) (by decide +kernel) r354)
  · exact Or.inl (branch_weaken a8224 a8736 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8226 a8736 (by decide +kernel) (by decide +kernel) r356))
  · exact Or.inl (branch_weaken a8224 a10272 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8232 a10272 (by decide +kernel) (by decide +kernel) r355))
  · exact Or.inl (branch_weaken a8224 a8224 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8224 a40992 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8352 a40992 (by decide +kernel) (by decide +kernel) r354))
  · exact Or.inl (branch_weaken a8224 a139296 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139296 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8224 a532512 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532512 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8224 a2105376 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105376 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a8396832 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396832 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8224 a33562656 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562656 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a134225952 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225952 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a536879136 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879136 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8224 a2147491872 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491872 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a8589942816 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942816 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a34359746592 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359746592) (by decide +kernel) (transport p5_01423 p4_2103 a524802 a34359746592 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8224 a137438961696 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961696 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a8224 a549755822112 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822112 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false)}

def a8712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false)}

def a10248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false)}

def a34359746568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false)}

theorem r503 : RobS (insert first (PHP 5 4)) 3 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8200 a8202 (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8200 a8202 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8200 a8200 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a8232 ((0,2),false) (by decide +kernel) (by decide +kernel) r355)
  · exact Or.inl (branch_weaken a8200 a8328 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8200 a8712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8712 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a10248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r361))
  · exact Or.inl (branch_weaken a8200 a8200 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a40968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40968 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a139272 ((2,0),false) (by decide +kernel) (by decide +kernel) r377)
  · exact Or.inl (branch_weaken a8200 a532488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a2105352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8200 a8396808 ((2,3),false) (by decide +kernel) (by decide +kernel) r375)
  · exact Or.inl (branch_weaken a8200 a33562632 ((3,0),false) (by decide +kernel) (by decide +kernel) r371)
  · exact Or.inl (branch_weaken a8200 a134225928 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a536879112 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879112 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8200 a2147491848 ((3,3),false) (by decide +kernel) (by decide +kernel) r368)
  · exact Or.inl (branch_weaken a8200 a8589942792 ((4,0),false) (by decide +kernel) (by decide +kernel) r359)
  · exact Or.inl (branch_weaken a8200 a34359746568 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359746568) (by decide +kernel) (transport p5_04123 p4_1203 a524802 a34359746568 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8200 a137438961672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8200 a549755822088 ((4,3),false) (by decide +kernel) (by decide +kernel) r357)

def a8194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false)}

def a8706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false)}

def a10242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false)}

def a34359746562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,1),false)}

theorem r504 : RobS (insert first (PHP 5 4)) 3 (↑a8194 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8194 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8194 a8202 (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8194 a8194 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8194 a8202 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8194 a8226 ((0,2),false) (by decide +kernel) (by decide +kernel) r356)
  · exact Or.inl (branch_weaken a8194 a8322 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8322 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8194 a8706 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a546 a8706 (by decide +kernel) (by decide +kernel) r364))
  · exact Or.inl (branch_weaken a8194 a10242 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10242 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8194 a8194 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8194 a40962 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40962 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8194 a139266 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139266 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8194 a532482 ((2,1),false) (by decide +kernel) (by decide +kernel) r382)
  · exact Or.inl (branch_weaken a8194 a2105346 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105346 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8194 a8396802 ((2,3),false) (by decide +kernel) (by decide +kernel) r385)
  · exact Or.inl (branch_weaken a8194 a33562626 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562626 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8194 a134225922 ((3,1),false) (by decide +kernel) (by decide +kernel) r373)
  · exact Or.inl (branch_weaken a8194 a536879106 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879106 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8194 a2147491842 ((3,3),false) (by decide +kernel) (by decide +kernel) r369)
  · exact Or.inl (branch_weaken a8194 a8589942786 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942786 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8194 a34359746562 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359746562) (by decide +kernel) (transport p5_04123 p4_0123 a2099202 a34359746562 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a8194 a137438961666 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961666 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a8194 a549755822082 ((4,3),false) (by decide +kernel) (by decide +kernel) r358)

def a2056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false)}

def a2568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false)}

def a34359740424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,1),false)}

theorem r505 : RobS (insert first (PHP 5 4)) 3 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2056 a2058 (by decide +kernel) r362)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2056 a2058 ((0,0),false) (by decide +kernel) (by decide +kernel) r362)
  · exact Or.inl (branch_weaken a2056 a2056 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a2088 ((0,2),false) (by decide +kernel) (by decide +kernel) r361)
  · exact Or.inl (branch_weaken a2056 a2184 ((0,3),false) (by decide +kernel) (by decide +kernel) r360)
  · exact Or.inl (branch_weaken a2056 a2568 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2058 a2568 (by decide +kernel) (by decide +kernel) r362))
  · exact Or.inl (branch_weaken a2056 a2056 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a10248 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r361))
  · exact Or.inl (branch_weaken a2056 a34824 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2184 a34824 (by decide +kernel) (by decide +kernel) r360))
  · exact Or.inl (branch_weaken a2056 a133128 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a526344 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a2099208 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a8390664 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390664 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a33556488 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a134219784 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a536872968 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872968 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a2147485704 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485704 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a8589936648 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a2056 a34359740424 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359740424) (by decide +kernel) (transport p5_01423 p4_1023 a131586 a34359740424 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a2056 a137438955528 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a2056 a549755815944 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) r386))

def a2050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false)}

def a2562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false)}

def a34359740418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false)}

theorem r506 : RobS (insert first (PHP 5 4)) 3 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2050 a2058 (by decide +kernel) r362)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2050 a2050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a2058 ((0,1),false) (by decide +kernel) (by decide +kernel) r362)
  · exact Or.inl (branch_weaken a2050 a2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2082 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r365))
  · exact Or.inl (branch_weaken a2050 a2050 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a10242 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10242 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a2050 a34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a2050 a133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a2050 a526338 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r379)
  · exact Or.inl (branch_weaken a2050 a8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) r378)
  · exact Or.inl (branch_weaken a2050 a33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a2050 a134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) r372)
  · exact Or.inl (branch_weaken a2050 a2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) r370)
  · exact Or.inl (branch_weaken a2050 a8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a2050 a34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359740418) (by decide +kernel) (transport p5_14023 p4_1023 a524802 a34359740418 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2050 a137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) r367)
  · exact Or.inl (branch_weaken a2050 a549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) r366)

def a514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false)}

def a34359738882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,1),false)}

theorem r507 : RobS (insert first (PHP 5 4)) 3 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a514 a522 (by decide +kernel) r365)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a514 a514 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a522 ((0,1),false) (by decide +kernel) (by decide +kernel) r365)
  · exact Or.inl (branch_weaken a514 a546 ((0,2),false) (by decide +kernel) (by decide +kernel) r364)
  · exact Or.inl (branch_weaken a514 a642 ((0,3),false) (by decide +kernel) (by decide +kernel) r363)
  · exact Or.inl (branch_weaken a514 a514 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a2562 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r365))
  · exact Or.inl (branch_weaken a514 a8706 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a546 a8706 (by decide +kernel) (by decide +kernel) r364))
  · exact Or.inl (branch_weaken a514 a33282 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a642 a33282 (by decide +kernel) (by decide +kernel) r363))
  · exact Or.inl (branch_weaken a514 a131586 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a514 a524802 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a514 a2097666 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097666 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a514 a8389122 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389122 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a514 a33554946 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a514 a134218242 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a514 a536871426 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871426 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a514 a2147484162 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484162 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a514 a8589935106 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a514 a34359738882 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738882) (by decide +kernel) (transport p5_01423 p4_0123 a524802 a34359738882 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a514 a137438953986 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953986 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a549755814402 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a549755813888 : Finset (Literal (Fin 5 × Fin 4)) := {((4,3),false)}

def a549755814400 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,3),false)}

def a549755815936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,3),false)}

def a549755822080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,3),false)}

def a549755846656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,3),false)}

def a584115552256 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false),((4,3),false)}

theorem r508 : RobS (insert first (PHP 5 4)) 4 (↑a549755813888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a549755813888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813888 a549755813890 (by decide +kernel) r465)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813888 a549755813890 ((0,0),false) (by decide +kernel) (by decide +kernel) r465)
  · exact Or.inl (branch_weaken a549755813888 a549755813896 ((0,1),false) (by decide +kernel) (by decide +kernel) r464)
  · exact Or.inl (branch_weaken a549755813888 a549755813920 ((0,2),false) (by decide +kernel) (by decide +kernel) r455)
  · exact Or.inl (branch_weaken a549755813888 a549755814016 ((0,3),false) (by decide +kernel) (by decide +kernel) r448)
  · exact Or.inl (branch_weaken a549755813888 a549755814400 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755813890 a549755814400 (by decide +kernel) (by decide +kernel) r465))
  · exact Or.inl (branch_weaken a549755813888 a549755815936 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755813896 a549755815936 (by decide +kernel) (by decide +kernel) r464))
  · exact Or.inl (branch_weaken a549755813888 a549755822080 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755813920 a549755822080 (by decide +kernel) (by decide +kernel) r455))
  · exact Or.inl (branch_weaken a549755813888 a549755846656 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755814016 a549755846656 (by decide +kernel) (by decide +kernel) r448))
  · exact Or.inl (branch_weaken a549755813888 a549755944960 ((2,0),false) (by decide +kernel) (by decide +kernel) r444)
  · exact Or.inl (branch_weaken a549755813888 a549756338176 ((2,1),false) (by decide +kernel) (by decide +kernel) r442)
  · exact Or.inl (branch_weaken a549755813888 a549757911040 ((2,2),false) (by decide +kernel) (by decide +kernel) r440)
  · exact Or.inl (branch_weaken a549755813888 a549764202496 ((2,3),false) (by decide +kernel) (by decide +kernel) r436)
  · exact Or.inl (branch_weaken a549755813888 a549789368320 ((3,0),false) (by decide +kernel) (by decide +kernel) r407)
  · exact Or.inl (branch_weaken a549755813888 a549890031616 ((3,1),false) (by decide +kernel) (by decide +kernel) r405)
  · exact Or.inl (branch_weaken a549755813888 a550292684800 ((3,2),false) (by decide +kernel) (by decide +kernel) r406)
  · exact Or.inl (branch_weaken a549755813888 a551903297536 ((3,3),false) (by decide +kernel) (by decide +kernel) r396)
  · exact Or.inl (branch_weaken a549755813888 a558345748480 ((4,0),false) (by decide +kernel) (by decide +kernel) r394)
  · exact Or.inl (branch_weaken a549755813888 a584115552256 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a584115552256) (by decide +kernel) (transport p5_40123 p4_1302 a10 a584115552256 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a549755813888 a687194767360 ((4,2),false) (by decide +kernel) (by decide +kernel) r393)
  · exact Or.inl (branch_weaken a549755813888 a549755813888 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953472 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false)}

def a137438953984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,2),false)}

def a137438955520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,2),false)}

def a137438961664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,2),false)}

def a137438986240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,2),false)}

def a171798691840 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false),((4,2),false)}

theorem r509 : RobS (insert first (PHP 5 4)) 4 (↑a137438953472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a137438953472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953472 a137438953474 (by decide +kernel) r467)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953472 a137438953474 ((0,0),false) (by decide +kernel) (by decide +kernel) r467)
  · exact Or.inl (branch_weaken a137438953472 a137438953480 ((0,1),false) (by decide +kernel) (by decide +kernel) r466)
  · exact Or.inl (branch_weaken a137438953472 a137438953504 ((0,2),false) (by decide +kernel) (by decide +kernel) r456)
  · exact Or.inl (branch_weaken a137438953472 a137438953600 ((0,3),false) (by decide +kernel) (by decide +kernel) r449)
  · exact Or.inl (branch_weaken a137438953472 a137438953984 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438953474 a137438953984 (by decide +kernel) (by decide +kernel) r467))
  · exact Or.inl (branch_weaken a137438953472 a137438955520 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438953480 a137438955520 (by decide +kernel) (by decide +kernel) r466))
  · exact Or.inl (branch_weaken a137438953472 a137438961664 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438953504 a137438961664 (by decide +kernel) (by decide +kernel) r456))
  · exact Or.inl (branch_weaken a137438953472 a137438986240 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438953600 a137438986240 (by decide +kernel) (by decide +kernel) r449))
  · exact Or.inl (branch_weaken a137438953472 a137439084544 ((2,0),false) (by decide +kernel) (by decide +kernel) r445)
  · exact Or.inl (branch_weaken a137438953472 a137439477760 ((2,1),false) (by decide +kernel) (by decide +kernel) r443)
  · exact Or.inl (branch_weaken a137438953472 a137441050624 ((2,2),false) (by decide +kernel) (by decide +kernel) r439)
  · exact Or.inl (branch_weaken a137438953472 a137447342080 ((2,3),false) (by decide +kernel) (by decide +kernel) r437)
  · exact Or.inl (branch_weaken a137438953472 a137472507904 ((3,0),false) (by decide +kernel) (by decide +kernel) r412)
  · exact Or.inl (branch_weaken a137438953472 a137573171200 ((3,1),false) (by decide +kernel) (by decide +kernel) r410)
  · exact Or.inl (branch_weaken a137438953472 a137975824384 ((3,2),false) (by decide +kernel) (by decide +kernel) r408)
  · exact Or.inl (branch_weaken a137438953472 a139586437120 ((3,3),false) (by decide +kernel) (by decide +kernel) r397)
  · exact Or.inl (branch_weaken a137438953472 a146028888064 ((4,0),false) (by decide +kernel) (by decide +kernel) r395)
  · exact Or.inl (branch_weaken a137438953472 a171798691840 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a171798691840) (by decide +kernel) (transport p5_40123 p4_1203 a10 a171798691840 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a137438953472 a137438953472 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953472 a687194767360 ((4,3),false) (by decide +kernel) (by decide +kernel) r393)

def a8589934592 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false)}

def a8589935104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false)}

def a8589936640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false)}

def a8589942784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false)}

def a8589967360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false)}

def a42949672960 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false),((4,1),false)}

theorem r510 : RobS (insert first (PHP 5 4)) 4 (↑a8589934592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8589934592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934592 a8589934594 (by decide +kernel) r468)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934592 a8589934594 ((0,0),false) (by decide +kernel) (by decide +kernel) r468)
  · exact Or.inl (branch_weaken a8589934592 a8589934600 ((0,1),false) (by decide +kernel) (by decide +kernel) r469)
  · exact Or.inl (branch_weaken a8589934592 a8589934624 ((0,2),false) (by decide +kernel) (by decide +kernel) r457)
  · exact Or.inl (branch_weaken a8589934592 a8589934720 ((0,3),false) (by decide +kernel) (by decide +kernel) r450)
  · exact Or.inl (branch_weaken a8589934592 a8589935104 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934594 a8589935104 (by decide +kernel) (by decide +kernel) r468))
  · exact Or.inl (branch_weaken a8589934592 a8589936640 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934600 a8589936640 (by decide +kernel) (by decide +kernel) r469))
  · exact Or.inl (branch_weaken a8589934592 a8589942784 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934624 a8589942784 (by decide +kernel) (by decide +kernel) r457))
  · exact Or.inl (branch_weaken a8589934592 a8589967360 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934720 a8589967360 (by decide +kernel) (by decide +kernel) r450))
  · exact Or.inl (branch_weaken a8589934592 a8590065664 ((2,0),false) (by decide +kernel) (by decide +kernel) r446)
  · exact Or.inl (branch_weaken a8589934592 a8590458880 ((2,1),false) (by decide +kernel) (by decide +kernel) r447)
  · exact Or.inl (branch_weaken a8589934592 a8592031744 ((2,2),false) (by decide +kernel) (by decide +kernel) r441)
  · exact Or.inl (branch_weaken a8589934592 a8598323200 ((2,3),false) (by decide +kernel) (by decide +kernel) r438)
  · exact Or.inl (branch_weaken a8589934592 a8623489024 ((3,0),false) (by decide +kernel) (by decide +kernel) r411)
  · exact Or.inl (branch_weaken a8589934592 a8724152320 ((3,1),false) (by decide +kernel) (by decide +kernel) r413)
  · exact Or.inl (branch_weaken a8589934592 a9126805504 ((3,2),false) (by decide +kernel) (by decide +kernel) r409)
  · exact Or.inl (branch_weaken a8589934592 a10737418240 ((3,3),false) (by decide +kernel) (by decide +kernel) r398)
  · exact Or.inl (branch_weaken a8589934592 a8589934592 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934592 a42949672960 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a42949672960) (by decide +kernel) (transport p5_40123 p4_0123 a10 a42949672960 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a8589934592 a146028888064 ((4,2),false) (by decide +kernel) (by decide +kernel) r395)
  · exact Or.inl (branch_weaken a8589934592 a558345748480 ((4,3),false) (by decide +kernel) (by decide +kernel) r394)

def a2147483648 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false)}

def a2147484160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false)}

def a2147485696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false)}

def a2147491840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false)}

def a2147516416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false)}

def a36507222016 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false)}

theorem r511 : RobS (insert first (PHP 5 4)) 4 (↑a2147483648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2147483648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483648 a2147483650 (by decide +kernel) r472)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483648 a2147483650 ((0,0),false) (by decide +kernel) (by decide +kernel) r472)
  · exact Or.inl (branch_weaken a2147483648 a2147483656 ((0,1),false) (by decide +kernel) (by decide +kernel) r471)
  · exact Or.inl (branch_weaken a2147483648 a2147483680 ((0,2),false) (by decide +kernel) (by decide +kernel) r470)
  · exact Or.inl (branch_weaken a2147483648 a2147483776 ((0,3),false) (by decide +kernel) (by decide +kernel) r451)
  · exact Or.inl (branch_weaken a2147483648 a2147484160 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483650 a2147484160 (by decide +kernel) (by decide +kernel) r472))
  · exact Or.inl (branch_weaken a2147483648 a2147485696 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483656 a2147485696 (by decide +kernel) (by decide +kernel) r471))
  · exact Or.inl (branch_weaken a2147483648 a2147491840 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483680 a2147491840 (by decide +kernel) (by decide +kernel) r470))
  · exact Or.inl (branch_weaken a2147483648 a2147516416 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483776 a2147516416 (by decide +kernel) (by decide +kernel) r451))
  · exact Or.inl (branch_weaken a2147483648 a2147614720 ((2,0),false) (by decide +kernel) (by decide +kernel) r433)
  · exact Or.inl (branch_weaken a2147483648 a2148007936 ((2,1),false) (by decide +kernel) (by decide +kernel) r415)
  · exact Or.inl (branch_weaken a2147483648 a2149580800 ((2,2),false) (by decide +kernel) (by decide +kernel) r431)
  · exact Or.inl (branch_weaken a2147483648 a2155872256 ((2,3),false) (by decide +kernel) (by decide +kernel) r419)
  · exact Or.inl (branch_weaken a2147483648 a2181038080 ((3,0),false) (by decide +kernel) (by decide +kernel) r402)
  · exact Or.inl (branch_weaken a2147483648 a2281701376 ((3,1),false) (by decide +kernel) (by decide +kernel) r399)
  · exact Or.inl (branch_weaken a2147483648 a2684354560 ((3,2),false) (by decide +kernel) (by decide +kernel) r400)
  · exact Or.inl (branch_weaken a2147483648 a2147483648 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483648 a10737418240 ((4,0),false) (by decide +kernel) (by decide +kernel) r398)
  · exact Or.inl (branch_weaken a2147483648 a36507222016 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a36507222016) (by decide +kernel) (transport p5_43012 p4_1302 a2050 a36507222016 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2147483648 a139586437120 ((4,2),false) (by decide +kernel) (by decide +kernel) r397)
  · exact Or.inl (branch_weaken a2147483648 a551903297536 ((4,3),false) (by decide +kernel) (by decide +kernel) r396)

#print axioms r511

end RUPResearch.KernelDominance7
