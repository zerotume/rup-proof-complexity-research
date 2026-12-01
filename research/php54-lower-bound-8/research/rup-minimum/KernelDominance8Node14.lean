import KernelDominance8Node13

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false)}

def a8712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false)}

def a536879112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false)}

def a34359746568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,1),false)}

theorem r224 : RobS (insert first (PHP 5 4)) 3 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8200 a8202 (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8200 a8202 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a8200 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a8232 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a8200 a8328 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a8712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8712 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a10248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a8200 a8200 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a40968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40968 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a139272 ((2,0),false) (by decide +kernel) (by decide +kernel) r159)
  · exact Or.inl (branch_weaken a8200 a532488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a2105352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a8396808 ((2,3),false) (by decide +kernel) (by decide +kernel) r158)
  · exact Or.inl (branch_weaken a8200 a33562632 ((3,0),false) (by decide +kernel) (by decide +kernel) r153)
  · exact Or.inl (branch_weaken a8200 a134225928 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10243 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a536879112 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536879112) (by decide +kernel) (transport p5_13024 p4_2103 a524802 a536879112 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8200 a2147491848 ((3,3),false) (by decide +kernel) (by decide +kernel) r151)
  · exact Or.inl (branch_weaken a8200 a8589942792 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a33562632 a8589942792 (by decide +kernel) (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a8200 a34359746568 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359746568) (by decide +kernel) (transport p5_04123 p4_1203 a524802 a34359746568 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a8200 a137438961672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a137977929882) (by decide +kernel) (transport p5_01234 p4_0132 a551911719018 a137977929882 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8200 a549755822088 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2147491848 a549755822088 (by decide +kernel) (by decide +kernel) r151))

def a2050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false)}

def a2082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false)}

def a2562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false)}

def a10242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false)}

def a536872962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false)}

def a8589936642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false)}

def a34359740418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,1),false)}

theorem r225 : RobS (insert first (PHP 5 4)) 3 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2050 a2058 (by decide +kernel) r150)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2050 a2050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a2058 ((0,1),false) (by decide +kernel) (by decide +kernel) r150)
  · exact Or.inl (branch_weaken a2050 a2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2082 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a2050 a2050 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a10242 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10242 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a2050 a34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a2050 a133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a2050 a526338 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r161)
  · exact Or.inl (branch_weaken a2050 a8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) r163)
  · exact Or.inl (branch_weaken a2050 a33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a2050 a134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01243 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2050 a536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536872962) (by decide +kernel) (transport p5_01324 p4_0123 a2099202 a536872962 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2050 a2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) r152)
  · exact Or.inl (branch_weaken a2050 a8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r168)))
  · exact Or.inl (branch_weaken a2050 a34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359740418) (by decide +kernel) (transport p5_14023 p4_1023 a524802 a34359740418 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2050 a137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) r157)
  · exact Or.inl (branch_weaken a2050 a549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) r156)

def a514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false)}

def a546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false)}

def a8706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false)}

def a2097666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false)}

def a536871426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false)}

def a8589935106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false)}

def a34359738882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,1),false)}

def a137438953986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,2),false)}

def a549755814402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,3),false)}

theorem r226 : RobS (insert first (PHP 5 4)) 3 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a514 a522 (by decide +kernel) r155)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a514 a514 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a522 ((0,1),false) (by decide +kernel) (by decide +kernel) r155)
  · exact Or.inl (branch_weaken a514 a546 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a522 a546 (by decide +kernel) (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a514 a642 ((0,3),false) (by decide +kernel) (by decide +kernel) r154)
  · exact Or.inl (branch_weaken a514 a514 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a2562 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a514 a8706 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a522 a8706 (by decide +kernel) (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a514 a33282 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a642 a33282 (by decide +kernel) (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a514 a131586 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a524802 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a514 a2097666 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097666 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a514 a8389122 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389122 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a514 a33554946 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a514 a134218242 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a536871426 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a536871426) (by decide +kernel) (transport p5_01324 p4_0213 a524802 a536871426 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a514 a2147484162 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484162 a11425415682 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 2 (↑a11425415682) (by decide +kernel) (transport p5_30124 p4_1230 a551911719018 a11425415682 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a8589935106 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) r166))
  · exact Or.inl (branch_weaken a514 a34359738882 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34359738882) (by decide +kernel) (transport p5_01423 p4_0123 a524802 a34359738882 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a514 a137438953986 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953986 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a514 a549755814402 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_2130 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2147483648 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false)}

def a2147483680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false)}

def a2147484160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false)}

def a2147485696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false)}

def a2147491840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false)}

def a2147516416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false)}

def a2149580800 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false)}

def a2684354560 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false)}

def a10737418240 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,0),false)}

def a36507222016 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,1),false)}

def a139586437120 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false),((4,2),false)}

theorem r227 : RobS (insert first (PHP 5 4)) 4 (↑a2147483648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2147483648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483648 a2147483650 (by decide +kernel) r205)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483648 a2147483650 ((0,0),false) (by decide +kernel) (by decide +kernel) r205)
  · exact Or.inl (branch_weaken a2147483648 a2147483656 ((0,1),false) (by decide +kernel) (by decide +kernel) r197)
  · exact Or.inl (branch_weaken a2147483648 a2147483680 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549755813896 a2147483680 (by decide +kernel) (by decide +kernel) r204))
  · exact Or.inl (branch_weaken a2147483648 a2147483776 ((0,3),false) (by decide +kernel) (by decide +kernel) r194)
  · exact Or.inl (branch_weaken a2147483648 a2147484160 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483650 a2147484160 (by decide +kernel) (by decide +kernel) r205))
  · exact Or.inl (branch_weaken a2147483648 a2147485696 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483656 a2147485696 (by decide +kernel) (by decide +kernel) r197))
  · exact Or.inl (branch_weaken a2147483648 a2147491840 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a549755813896 a2147491840 (by decide +kernel) (by decide +kernel) r204))
  · exact Or.inl (branch_weaken a2147483648 a2147516416 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483776 a2147516416 (by decide +kernel) (by decide +kernel) r194))
  · exact Or.inl (branch_weaken a2147483648 a2147614720 ((2,0),false) (by decide +kernel) (by decide +kernel) r192)
  · exact Or.inl (branch_weaken a2147483648 a2148007936 ((2,1),false) (by decide +kernel) (by decide +kernel) r179)
  · exact Or.inl (branch_weaken a2147483648 a2149580800 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549756338176 a2149580800 (by decide +kernel) (by decide +kernel) r190))
  · exact Or.inl (branch_weaken a2147483648 a2155872256 ((2,3),false) (by decide +kernel) (by decide +kernel) r188)
  · exact Or.inl (branch_weaken a2147483648 a2181038080 ((3,0),false) (by decide +kernel) (by decide +kernel) r170)
  · exact Or.inl (branch_weaken a2147483648 a2281701376 ((3,1),false) (by decide +kernel) (by decide +kernel) r169)
  · exact Or.inl (branch_weaken a2147483648 a2684354560 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a2684354560) (by decide +kernel) (transport p5_30124 p4_2301 a10 a2684354560 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a2147483648 a2147483648 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483648 a10737418240 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549789368320 a10737418240 (by decide +kernel) (by decide +kernel) r174))
  · exact Or.inl (branch_weaken a2147483648 a36507222016 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a36507222016) (by decide +kernel) (transport p5_43012 p4_1302 a2050 a36507222016 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2147483648 a139586437120 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a549890031616 a139586437120 (by decide +kernel) (by decide +kernel) r173))
  · exact Or.inl (branch_weaken a2147483648 a551903297536 ((4,3),false) (by decide +kernel) (by decide +kernel) r172)

def a134217728 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false)}

def a134217760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false)}

def a134218240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false)}

def a134219776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false)}

def a134225920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false)}

def a134250496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false)}

def a136314880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false)}

def a671088640 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false)}

def a8724152320 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false)}

def a34493956096 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false)}

theorem r228 : RobS (insert first (PHP 5 4)) 4 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217728 a134217730 (by decide +kernel) r207)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217728 a134217730 ((0,0),false) (by decide +kernel) (by decide +kernel) r207)
  · exact Or.inl (branch_weaken a134217728 a134217736 ((0,1),false) (by decide +kernel) (by decide +kernel) r198)
  · exact Or.inl (branch_weaken a134217728 a134217760 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137438953480 a134217760 (by decide +kernel) (by decide +kernel) r206))
  · exact Or.inl (branch_weaken a134217728 a134217856 ((0,3),false) (by decide +kernel) (by decide +kernel) r195)
  · exact Or.inl (branch_weaken a134217728 a134218240 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217730 a134218240 (by decide +kernel) (by decide +kernel) r207))
  · exact Or.inl (branch_weaken a134217728 a134219776 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217736 a134219776 (by decide +kernel) (by decide +kernel) r198))
  · exact Or.inl (branch_weaken a134217728 a134225920 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a137438953480 a134225920 (by decide +kernel) (by decide +kernel) r206))
  · exact Or.inl (branch_weaken a134217728 a134250496 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217856 a134250496 (by decide +kernel) (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a134217728 a134348800 ((2,0),false) (by decide +kernel) (by decide +kernel) r187)
  · exact Or.inl (branch_weaken a134217728 a134742016 ((2,1),false) (by decide +kernel) (by decide +kernel) r178)
  · exact Or.inl (branch_weaken a134217728 a136314880 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137439477760 a136314880 (by decide +kernel) (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a134217728 a142606336 ((2,3),false) (by decide +kernel) (by decide +kernel) r186)
  · exact Or.inl (branch_weaken a134217728 a167772160 ((3,0),false) (by decide +kernel) (by decide +kernel) r171)
  · exact Or.inl (branch_weaken a134217728 a134217728 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217728 a671088640 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a671088640) (by decide +kernel) (transport p5_30124 p4_1203 a10 a671088640 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a134217728 a2281701376 ((3,3),false) (by decide +kernel) (by decide +kernel) r169)
  · exact Or.inl (branch_weaken a134217728 a8724152320 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a137472507904 a8724152320 (by decide +kernel) (by decide +kernel) r177))
  · exact Or.inl (branch_weaken a134217728 a34493956096 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34493956096) (by decide +kernel) (transport p5_34012 p4_1023 a514 a34493956096 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a134217728 a137573171200 ((4,2),false) (by decide +kernel) (by decide +kernel) r175)
  · exact Or.inl (branch_weaken a134217728 a549890031616 ((4,3),false) (by decide +kernel) (by decide +kernel) r173)

def a33554432 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false)}

def a33554464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false)}

def a33554944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false)}

def a33556480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false)}

def a33562624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false)}

def a33587200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false)}

def a35651584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false)}

def a570425344 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false)}

def a34393292800 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false)}

theorem r229 : RobS (insert first (PHP 5 4)) 4 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554432 a33554434 (by decide +kernel) r208)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554432 a33554434 ((0,0),false) (by decide +kernel) (by decide +kernel) r208)
  · exact Or.inl (branch_weaken a33554432 a33554440 ((0,1),false) (by decide +kernel) (by decide +kernel) r199)
  · exact Or.inl (branch_weaken a33554432 a33554464 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8589934600 a33554464 (by decide +kernel) (by decide +kernel) r209))
  · exact Or.inl (branch_weaken a33554432 a33554560 ((0,3),false) (by decide +kernel) (by decide +kernel) r196)
  · exact Or.inl (branch_weaken a33554432 a33554944 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554434 a33554944 (by decide +kernel) (by decide +kernel) r208))
  · exact Or.inl (branch_weaken a33554432 a33556480 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554440 a33556480 (by decide +kernel) (by decide +kernel) r199))
  · exact Or.inl (branch_weaken a33554432 a33562624 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8589934600 a33562624 (by decide +kernel) (by decide +kernel) r209))
  · exact Or.inl (branch_weaken a33554432 a33587200 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554560 a33587200 (by decide +kernel) (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a33554432 a33685504 ((2,0),false) (by decide +kernel) (by decide +kernel) r191)
  · exact Or.inl (branch_weaken a33554432 a34078720 ((2,1),false) (by decide +kernel) (by decide +kernel) r180)
  · exact Or.inl (branch_weaken a33554432 a35651584 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8590458880 a35651584 (by decide +kernel) (by decide +kernel) r193))
  · exact Or.inl (branch_weaken a33554432 a41943040 ((2,3),false) (by decide +kernel) (by decide +kernel) r189)
  · exact Or.inl (branch_weaken a33554432 a33554432 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554432 a167772160 ((3,1),false) (by decide +kernel) (by decide +kernel) r171)
  · exact Or.inl (branch_weaken a33554432 a570425344 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a570425344) (by decide +kernel) (transport p5_30124 p4_0213 a10 a570425344 (by decide +kernel) RUPResearch.KernelBase.r38)))
  · exact Or.inl (branch_weaken a33554432 a2181038080 ((3,3),false) (by decide +kernel) (by decide +kernel) r170)
  · exact Or.inl (branch_weaken a33554432 a8623489024 ((4,0),false) (by decide +kernel) (by decide +kernel) r176)
  · exact Or.inl (branch_weaken a33554432 a34393292800 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34393292800) (by decide +kernel) (transport p5_34012 p4_0123 a2050 a34393292800 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a33554432 a137472507904 ((4,2),false) (by decide +kernel) (by decide +kernel) r177)
  · exact Or.inl (branch_weaken a33554432 a549789368320 ((4,3),false) (by decide +kernel) (by decide +kernel) r174)

def a524288 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false)}

def a524320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false)}

def a524800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false)}

def a526336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false)}

def a532480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false)}

def a557056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false)}

def a537395200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false)}

def a34360262656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false)}

theorem r230 : RobS (insert first (PHP 5 4)) 4 (↑a524288 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a524288 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524288 a524290 (by decide +kernel) r215)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524288 a524290 ((0,0),false) (by decide +kernel) (by decide +kernel) r215)
  · exact Or.inl (branch_weaken a524288 a524296 ((0,1),false) (by decide +kernel) (by decide +kernel) r210)
  · exact Or.inl (branch_weaken a524288 a524320 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2097160 a524320 (by decide +kernel) (by decide +kernel) r211))
  · exact Or.inl (branch_weaken a524288 a524416 ((0,3),false) (by decide +kernel) (by decide +kernel) r214)
  · exact Or.inl (branch_weaken a524288 a524800 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524290 a524800 (by decide +kernel) (by decide +kernel) r215))
  · exact Or.inl (branch_weaken a524288 a526336 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524296 a526336 (by decide +kernel) (by decide +kernel) r210))
  · exact Or.inl (branch_weaken a524288 a532480 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a2097160 a532480 (by decide +kernel) (by decide +kernel) r211))
  · exact Or.inl (branch_weaken a524288 a557056 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524416 a557056 (by decide +kernel) (by decide +kernel) r214))
  · exact Or.inl (branch_weaken a524288 a655360 ((2,0),false) (by decide +kernel) (by decide +kernel) r183)
  · exact Or.inl (branch_weaken a524288 a524288 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524288 a2621440 ((2,2),false) (by decide +kernel) (by decide +kernel) r181)
  · exact Or.inl (branch_weaken a524288 a8912896 ((2,3),false) (by decide +kernel) (by decide +kernel) r182)
  · exact Or.inl (branch_weaken a524288 a34078720 ((3,0),false) (by decide +kernel) (by decide +kernel) r180)
  · exact Or.inl (branch_weaken a524288 a134742016 ((3,1),false) (by decide +kernel) (by decide +kernel) r178)
  · exact Or.inl (branch_weaken a524288 a537395200 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a537395200) (by decide +kernel) (transport p5_23014 p4_1203 a2050 a537395200 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a524288 a2148007936 ((3,3),false) (by decide +kernel) (by decide +kernel) r179)
  · exact Or.inl (branch_weaken a524288 a8590458880 ((4,0),false) (by decide +kernel) (by decide +kernel) r193)
  · exact Or.inl (branch_weaken a524288 a34360262656 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34360262656) (by decide +kernel) (transport p5_24013 p4_1023 a514 a34360262656 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a524288 a137439477760 ((4,2),false) (by decide +kernel) (by decide +kernel) r185)
  · exact Or.inl (branch_weaken a524288 a549756338176 ((4,3),false) (by decide +kernel) (by decide +kernel) r190)

def a8388608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false)}

def a8388640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false)}

def a8389120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false)}

def a8390656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false)}

def a8396800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false)}

def a8421376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false)}

def a10485760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false)}

def a545259520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false)}

def a8598323200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,0),false)}

def a34368126976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,1),false)}

def a137447342080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,2),false)}

def a549764202496 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,3),false)}

theorem r231 : RobS (insert first (PHP 5 4)) 4 (↑a8388608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8388608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388608 a8388610 (by decide +kernel) r219)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388608 a8388610 ((0,0),false) (by decide +kernel) (by decide +kernel) r219)
  · exact Or.inl (branch_weaken a8388608 a8388616 ((0,1),false) (by decide +kernel) (by decide +kernel) r212)
  · exact Or.inl (branch_weaken a8388608 a8388640 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8388616 a8388640 (by decide +kernel) (by decide +kernel) r212))
  · exact Or.inl (branch_weaken a8388608 a8388736 ((0,3),false) (by decide +kernel) (by decide +kernel) r216)
  · exact Or.inl (branch_weaken a8388608 a8389120 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388610 a8389120 (by decide +kernel) (by decide +kernel) r219))
  · exact Or.inl (branch_weaken a8388608 a8390656 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388616 a8390656 (by decide +kernel) (by decide +kernel) r212))
  · exact Or.inl (branch_weaken a8388608 a8396800 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8388616 a8396800 (by decide +kernel) (by decide +kernel) r212))
  · exact Or.inl (branch_weaken a8388608 a8421376 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388736 a8421376 (by decide +kernel) (by decide +kernel) r216))
  · exact Or.inl (branch_weaken a8388608 a8519680 ((2,0),false) (by decide +kernel) (by decide +kernel) r184)
  · exact Or.inl (branch_weaken a8388608 a8912896 ((2,1),false) (by decide +kernel) (by decide +kernel) r182)
  · exact Or.inl (branch_weaken a8388608 a10485760 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8912896 a10485760 (by decide +kernel) (by decide +kernel) r182))
  · exact Or.inl (branch_weaken a8388608 a8388608 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388608 a41943040 ((3,0),false) (by decide +kernel) (by decide +kernel) r189)
  · exact Or.inl (branch_weaken a8388608 a142606336 ((3,1),false) (by decide +kernel) (by decide +kernel) r186)
  · exact Or.inl (branch_weaken a8388608 a545259520 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a545259520) (by decide +kernel) (transport p5_32014 p4_2301 a2050 a545259520 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a8388608 a2155872256 ((3,3),false) (by decide +kernel) (by decide +kernel) r188)
  · exact Or.inl (branch_weaken a8388608 a8598323200 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a41943040 a8598323200 (by decide +kernel) (by decide +kernel) r189))
  · exact Or.inl (branch_weaken a8388608 a34368126976 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34368126976) (by decide +kernel) (transport p5_42013 p4_1302 a2050 a34368126976 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a8388608 a137447342080 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a142606336 a137447342080 (by decide +kernel) (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8388608 a549764202496 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2155872256 a549764202496 (by decide +kernel) (by decide +kernel) r188))

def a131072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false)}

def a131104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false)}

def a131584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false)}

def a133120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false)}

def a139264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false)}

def a163840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false)}

def a2228224 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false)}

def a537001984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false)}

def a8590065664 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false)}

def a34359869440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,1),false)}

def a137439084544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,2),false)}

def a549755944960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,3),false)}

theorem r232 : RobS (insert first (PHP 5 4)) 4 (↑a131072 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a131072 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131072 a131074 (by decide +kernel) r217)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131072 a131074 ((0,0),false) (by decide +kernel) (by decide +kernel) r217)
  · exact Or.inl (branch_weaken a131072 a131080 ((0,1),false) (by decide +kernel) (by decide +kernel) r213)
  · exact Or.inl (branch_weaken a131072 a131104 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a131080 a131104 (by decide +kernel) (by decide +kernel) r213))
  · exact Or.inl (branch_weaken a131072 a131200 ((0,3),false) (by decide +kernel) (by decide +kernel) r218)
  · exact Or.inl (branch_weaken a131072 a131584 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131074 a131584 (by decide +kernel) (by decide +kernel) r217))
  · exact Or.inl (branch_weaken a131072 a133120 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131080 a133120 (by decide +kernel) (by decide +kernel) r213))
  · exact Or.inl (branch_weaken a131072 a139264 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a131080 a139264 (by decide +kernel) (by decide +kernel) r213))
  · exact Or.inl (branch_weaken a131072 a163840 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131200 a163840 (by decide +kernel) (by decide +kernel) r218))
  · exact Or.inl (branch_weaken a131072 a131072 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131072 a655360 ((2,1),false) (by decide +kernel) (by decide +kernel) r183)
  · exact Or.inl (branch_weaken a131072 a2228224 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a655360 a2228224 (by decide +kernel) (by decide +kernel) r183))
  · exact Or.inl (branch_weaken a131072 a8519680 ((2,3),false) (by decide +kernel) (by decide +kernel) r184)
  · exact Or.inl (branch_weaken a131072 a33685504 ((3,0),false) (by decide +kernel) (by decide +kernel) r191)
  · exact Or.inl (branch_weaken a131072 a134348800 ((3,1),false) (by decide +kernel) (by decide +kernel) r187)
  · exact Or.inl (branch_weaken a131072 a537001984 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a537001984) (by decide +kernel) (transport p5_23014 p4_0213 a2050 a537001984 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a131072 a2147614720 ((3,3),false) (by decide +kernel) (by decide +kernel) r192)
  · exact Or.inl (branch_weaken a131072 a8590065664 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a33685504 a8590065664 (by decide +kernel) (by decide +kernel) r191))
  · exact Or.inl (branch_weaken a131072 a34359869440 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359869440) (by decide +kernel) (transport p5_24013 p4_0123 a2050 a34359869440 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a131072 a137439084544 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134348800 a137439084544 (by decide +kernel) (by decide +kernel) r187))
  · exact Or.inl (branch_weaken a131072 a549755944960 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2147614720 a549755944960 (by decide +kernel) (by decide +kernel) r192))

def a128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false)}

def a160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false)}

def a640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false)}

def a2176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false)}

def a8320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false)}

def a2097280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false)}

def a536871040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false)}

def a8589934720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,0),false)}

def a34359738496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false)}

def a137438953600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,2),false)}

def a549755814016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,3),false)}

theorem r233 : RobS (insert first (PHP 5 4)) 4 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a128 a130 (by decide +kernel) r202)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a128 a130 ((0,0),false) (by decide +kernel) (by decide +kernel) r202)
  · exact Or.inl (branch_weaken a128 a136 ((0,1),false) (by decide +kernel) (by decide +kernel) r200)
  · exact Or.inl (branch_weaken a128 a160 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a136 a160 (by decide +kernel) (by decide +kernel) r200))
  · exact Or.inl (branch_weaken a128 a128 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a128 a640 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32770 a640 (by decide +kernel) (by decide +kernel) r222))
  · exact Or.inl (branch_weaken a128 a2176 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32776 a2176 (by decide +kernel) (by decide +kernel) r221))
  · exact Or.inl (branch_weaken a128 a8320 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a32776 a8320 (by decide +kernel) (by decide +kernel) r221))
  · exact Or.inl (branch_weaken a128 a32896 ((1,3),false) (by decide +kernel) (by decide +kernel) r220)
  · exact Or.inl (branch_weaken a128 a131200 ((2,0),false) (by decide +kernel) (by decide +kernel) r218)
  · exact Or.inl (branch_weaken a128 a524416 ((2,1),false) (by decide +kernel) (by decide +kernel) r214)
  · exact Or.inl (branch_weaken a128 a2097280 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524416 a2097280 (by decide +kernel) (by decide +kernel) r214))
  · exact Or.inl (branch_weaken a128 a8388736 ((2,3),false) (by decide +kernel) (by decide +kernel) r216)
  · exact Or.inl (branch_weaken a128 a33554560 ((3,0),false) (by decide +kernel) (by decide +kernel) r196)
  · exact Or.inl (branch_weaken a128 a134217856 ((3,1),false) (by decide +kernel) (by decide +kernel) r195)
  · exact Or.inl (branch_weaken a128 a536871040 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a536871040) (by decide +kernel) (transport p5_30124 p4_2301 a2050 a536871040 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a128 a2147483776 ((3,3),false) (by decide +kernel) (by decide +kernel) r194)
  · exact Or.inl (branch_weaken a128 a8589934720 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a33554560 a8589934720 (by decide +kernel) (by decide +kernel) r196))
  · exact Or.inl (branch_weaken a128 a34359738496 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738496) (by decide +kernel) (transport p5_40123 p4_1302 a2050 a34359738496 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a128 a137438953600 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217856 a137438953600 (by decide +kernel) (by decide +kernel) r195))
  · exact Or.inl (branch_weaken a128 a549755814016 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2147483776 a549755814016 (by decide +kernel) (by decide +kernel) r194))

def a8 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false)}

def a520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false)}

def a536870920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false)}

def a34359738376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false)}

theorem r234 : RobS (insert first (PHP 5 4)) 4 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8 a10 (by decide +kernel) r203)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8 a10 ((0,0),false) (by decide +kernel) (by decide +kernel) r203)
  · exact Or.inl (branch_weaken a8 a8 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8 a40 ((0,2),false) (by decide +kernel) (by decide +kernel) r201)
  · exact Or.inl (branch_weaken a8 a136 ((0,3),false) (by decide +kernel) (by decide +kernel) r200)
  · exact Or.inl (branch_weaken a8 a520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2050 a520 (by decide +kernel) (by decide +kernel) r225))
  · exact Or.inl (branch_weaken a8 a2056 ((1,1),false) (by decide +kernel) (by decide +kernel) r223)
  · exact Or.inl (branch_weaken a8 a8200 ((1,2),false) (by decide +kernel) (by decide +kernel) r224)
  · exact Or.inl (branch_weaken a8 a32776 ((1,3),false) (by decide +kernel) (by decide +kernel) r221)
  · exact Or.inl (branch_weaken a8 a131080 ((2,0),false) (by decide +kernel) (by decide +kernel) r213)
  · exact Or.inl (branch_weaken a8 a524296 ((2,1),false) (by decide +kernel) (by decide +kernel) r210)
  · exact Or.inl (branch_weaken a8 a2097160 ((2,2),false) (by decide +kernel) (by decide +kernel) r211)
  · exact Or.inl (branch_weaken a8 a8388616 ((2,3),false) (by decide +kernel) (by decide +kernel) r212)
  · exact Or.inl (branch_weaken a8 a33554440 ((3,0),false) (by decide +kernel) (by decide +kernel) r199)
  · exact Or.inl (branch_weaken a8 a134217736 ((3,1),false) (by decide +kernel) (by decide +kernel) r198)
  · exact Or.inl (branch_weaken a8 a536870920 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a536870920) (by decide +kernel) (transport p5_03124 p4_1203 a2050 a536870920 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a8 a2147483656 ((3,3),false) (by decide +kernel) (by decide +kernel) r197)
  · exact Or.inl (branch_weaken a8 a8589934600 ((4,0),false) (by decide +kernel) (by decide +kernel) r209)
  · exact Or.inl (branch_weaken a8 a34359738376 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738376) (by decide +kernel) (transport p5_04123 p4_1023 a514 a34359738376 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a8 a137438953480 ((4,2),false) (by decide +kernel) (by decide +kernel) r206)
  · exact Or.inl (branch_weaken a8 a549755813896 ((4,3),false) (by decide +kernel) (by decide +kernel) r204)

def a2 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false)}

def a34 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false)}

def a8194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false)}

def a2097154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false)}

def a536870914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false)}

def a8589934594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false)}

def a34359738370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false)}

def a137438953474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false)}

def a549755813890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,3),false)}

theorem r235 : RobS (insert first (PHP 5 4)) 4 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2 a10 (by decide +kernel) r203)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2 a2 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) r203)
  · exact Or.inl (branch_weaken a2 a34 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a10 a34 (by decide +kernel) (by decide +kernel) r203))
  · exact Or.inl (branch_weaken a2 a130 ((0,3),false) (by decide +kernel) (by decide +kernel) r202)
  · exact Or.inl (branch_weaken a2 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) r226)
  · exact Or.inl (branch_weaken a2 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r225)
  · exact Or.inl (branch_weaken a2 a8194 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2050 a8194 (by decide +kernel) (by decide +kernel) r225))
  · exact Or.inl (branch_weaken a2 a32770 ((1,3),false) (by decide +kernel) (by decide +kernel) r222)
  · exact Or.inl (branch_weaken a2 a131074 ((2,0),false) (by decide +kernel) (by decide +kernel) r217)
  · exact Or.inl (branch_weaken a2 a524290 ((2,1),false) (by decide +kernel) (by decide +kernel) r215)
  · exact Or.inl (branch_weaken a2 a2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524290 a2097154 (by decide +kernel) (by decide +kernel) r215))
  · exact Or.inl (branch_weaken a2 a8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) r219)
  · exact Or.inl (branch_weaken a2 a33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) r208)
  · exact Or.inl (branch_weaken a2 a134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) r207)
  · exact Or.inl (branch_weaken a2 a536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 3 (↑a536870914) (by decide +kernel) (transport p5_03124 p4_0213 a2050 a536870914 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) r205)
  · exact Or.inl (branch_weaken a2 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a33554434 a8589934594 (by decide +kernel) (by decide +kernel) r208))
  · exact Or.inl (branch_weaken a2 a34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738370) (by decide +kernel) (transport p5_04123 p4_0123 a2050 a34359738370 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217730 a137438953474 (by decide +kernel) (by decide +kernel) r207))
  · exact Or.inl (branch_weaken a2 a549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2147483650 a549755813890 (by decide +kernel) (by decide +kernel) r205))

def a0 : Finset (Literal (Fin 5 × Fin 4)) := ∅

def a32 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false)}

def a512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false)}

def a2048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false)}

def a8192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false)}

def a32768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false)}

def a2097152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false)}

def a536870912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false)}

def a8589934592 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false)}

def a34359738368 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false)}

def a137438953472 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false)}

def a549755813888 : Finset (Literal (Fin 5 × Fin 4)) := {((4,3),false)}

theorem r236 : RobS (insert first (PHP 5 4)) 5 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 4 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a0 a2 (by decide +kernel) r235)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a0 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) r235)
  · exact Or.inl (branch_weaken a0 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) r234)
  · exact Or.inl (branch_weaken a0 a32 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a8 a32 (by decide +kernel) (by decide +kernel) r234))
  · exact Or.inl (branch_weaken a0 a128 ((0,3),false) (by decide +kernel) (by decide +kernel) r233)
  · exact Or.inl (branch_weaken a0 a512 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2 a512 (by decide +kernel) (by decide +kernel) r235))
  · exact Or.inl (branch_weaken a0 a2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8 a2048 (by decide +kernel) (by decide +kernel) r234))
  · exact Or.inl (branch_weaken a0 a8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10243 p4_0213 first a8 a8192 (by decide +kernel) (by decide +kernel) r234))
  · exact Or.inl (branch_weaken a0 a32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a128 a32768 (by decide +kernel) (by decide +kernel) r233))
  · exact Or.inl (branch_weaken a0 a131072 ((2,0),false) (by decide +kernel) (by decide +kernel) r232)
  · exact Or.inl (branch_weaken a0 a524288 ((2,1),false) (by decide +kernel) (by decide +kernel) r230)
  · exact Or.inl (branch_weaken a0 a2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a524288 a2097152 (by decide +kernel) (by decide +kernel) r230))
  · exact Or.inl (branch_weaken a0 a8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) r231)
  · exact Or.inl (branch_weaken a0 a33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) r229)
  · exact Or.inl (branch_weaken a0 a134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) r228)
  · exact Or.inl (branch_weaken a0 a536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),false)) (by decide +kernel) 4 (↑a536870912) (by decide +kernel) (transport p5_30124 p4_2013 a2 a536870912 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) r227)
  · exact Or.inl (branch_weaken a0 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a33554432 a8589934592 (by decide +kernel) (by decide +kernel) r229))
  · exact Or.inl (branch_weaken a0 a34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 4 (↑a34359738368) (by decide +kernel) (transport p5_40123 p4_1023 a2 a34359738368 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a134217728 a137438953472 (by decide +kernel) (by decide +kernel) r228))
  · exact Or.inl (branch_weaken a0 a549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01243 p4_0213 first a2147483648 a549755813888 (by decide +kernel) (by decide +kernel) r227))

#print axioms r236

end RUPResearch.KernelDominance8
