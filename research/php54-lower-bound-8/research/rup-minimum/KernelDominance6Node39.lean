import KernelDominance6Node38

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a32770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false)}

def a33282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false)}

def a34818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false)}

def a40962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false)}

theorem r624 : RobS (insert first (PHP 5 4)) 3 (↑a32770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a32770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32770 a32778 (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r485))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32770 a32770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32770 a32778 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a32778 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32770 a32802 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a32802 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32770 a32898 ((0,3),false) (by decide +kernel) (by decide +kernel) r447)
  · exact Or.inl (branch_weaken a32770 a33282 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a642 a33282 (by decide +kernel) (by decide +kernel) r468))
  · exact Or.inl (branch_weaken a32770 a34818 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a32770 a40962 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a40962 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a32770 a32770 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32770 a163842 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a163842 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a32770 a557058 ((2,1),false) (by decide +kernel) (by decide +kernel) r494)
  · exact Or.inl (branch_weaken a32770 a2129922 ((2,2),false) (by decide +kernel) (by decide +kernel) r489)
  · exact Or.inl (branch_weaken a32770 a8421378 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8421378 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32770 a33587202 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a32770 a134250498 ((3,1),false) (by decide +kernel) (by decide +kernel) r457)
  · exact Or.inl (branch_weaken a32770 a536903682 ((3,2),false) (by decide +kernel) (by decide +kernel) r456)
  · exact Or.inl (branch_weaken a32770 a2147516418 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516418 a551911719018 (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a32770 a8589967362 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967362 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a32770 a34359771138 ((4,1),false) (by decide +kernel) (by decide +kernel) r451)
  · exact Or.inl (branch_weaken a32770 a137438986242 ((4,2),false) (by decide +kernel) (by decide +kernel) r449)
  · exact Or.inl (branch_weaken a32770 a549755846658 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846658 a551911719018 (by decide +kernel) r485))

def a8224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false)}

def a8736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false)}

def a10272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false)}

theorem r625 : RobS (insert first (PHP 5 4)) 3 (↑a8224 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8224 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8224 a8226 (by decide +kernel) r460)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8224 a8226 ((0,0),false) (by decide +kernel) (by decide +kernel) r460)
  · exact Or.inl (branch_weaken a8224 a8232 ((0,1),false) (by decide +kernel) (by decide +kernel) r459)
  · exact Or.inl (branch_weaken a8224 a8224 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8224 a8352 ((0,3),false) (by decide +kernel) (by decide +kernel) r458)
  · exact Or.inl (branch_weaken a8224 a8736 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8226 a8736 (by decide +kernel) (by decide +kernel) r460))
  · exact Or.inl (branch_weaken a8224 a10272 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8232 a10272 (by decide +kernel) (by decide +kernel) r459))
  · exact Or.inl (branch_weaken a8224 a8224 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8224 a40992 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8352 a40992 (by decide +kernel) (by decide +kernel) r458))
  · exact Or.inl (branch_weaken a8224 a139296 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139296 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8224 a532512 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532512 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8224 a2105376 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105376 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a8396832 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8396832 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8224 a33562656 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562656 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a134225952 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225952 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a536879136 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879136 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8224 a2147491872 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491872 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a8589942816 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942816 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a34359746592 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746592 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8224 a137438961696 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961696 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a8224 a549755822112 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755822112 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false)}

def a8712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,2),false)}

def a10248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false)}

theorem r626 : RobS (insert first (PHP 5 4)) 3 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8200 a8202 (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8200 a8202 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8200 a8200 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a8232 ((0,2),false) (by decide +kernel) (by decide +kernel) r459)
  · exact Or.inl (branch_weaken a8200 a8328 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8328 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8200 a8712 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8712 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a8200 a10248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r466))
  · exact Or.inl (branch_weaken a8200 a8200 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a40968 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40968 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a8200 a139272 ((2,0),false) (by decide +kernel) (by decide +kernel) r493)
  · exact Or.inl (branch_weaken a8200 a532488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a532488 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a8200 a2105352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105352 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8200 a8396808 ((2,3),false) (by decide +kernel) (by decide +kernel) r490)
  · exact Or.inl (branch_weaken a8200 a33562632 ((3,0),false) (by decide +kernel) (by decide +kernel) r476)
  · exact Or.inl (branch_weaken a8200 a134225928 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a8200 a536879112 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879112 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8200 a2147491848 ((3,3),false) (by decide +kernel) (by decide +kernel) r473)
  · exact Or.inl (branch_weaken a8200 a8589942792 ((4,0),false) (by decide +kernel) (by decide +kernel) r463)
  · exact Or.inl (branch_weaken a8200 a34359746568 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359746568 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a8200 a137438961672 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8200 a549755822088 ((4,3),false) (by decide +kernel) (by decide +kernel) r461)

def a8194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false)}

def a8706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false)}

def a10242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false)}

theorem r627 : RobS (insert first (PHP 5 4)) 3 (↑a8194 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8194 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8194 a8202 (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8194 a8194 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8194 a8202 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8202 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8194 a8226 ((0,2),false) (by decide +kernel) (by decide +kernel) r460)
  · exact Or.inl (branch_weaken a8194 a8322 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8322 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8194 a8706 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a546 a8706 (by decide +kernel) (by decide +kernel) r469))
  · exact Or.inl (branch_weaken a8194 a10242 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10242 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8194 a8194 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8194 a40962 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a40962 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8194 a139266 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139266 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8194 a532482 ((2,1),false) (by decide +kernel) (by decide +kernel) r495)
  · exact Or.inl (branch_weaken a8194 a2105346 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2105346 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8194 a8396802 ((2,3),false) (by decide +kernel) (by decide +kernel) r491)
  · exact Or.inl (branch_weaken a8194 a33562626 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562626 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8194 a134225922 ((3,1),false) (by decide +kernel) (by decide +kernel) r477)
  · exact Or.inl (branch_weaken a8194 a536879106 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879106 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8194 a2147491842 ((3,3),false) (by decide +kernel) (by decide +kernel) r474)
  · exact Or.inl (branch_weaken a8194 a8589942786 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942786 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8194 a34359746562 ((4,1),false) (by decide +kernel) (by decide +kernel) r464)
  · exact Or.inl (branch_weaken a8194 a137438961666 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961666 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8194 a549755822082 ((4,3),false) (by decide +kernel) (by decide +kernel) r462)

def a2056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false)}

def a2568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false)}

theorem r628 : RobS (insert first (PHP 5 4)) 3 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2056 a2058 (by decide +kernel) r467)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2056 a2058 ((0,0),false) (by decide +kernel) (by decide +kernel) r467)
  · exact Or.inl (branch_weaken a2056 a2056 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a2088 ((0,2),false) (by decide +kernel) (by decide +kernel) r466)
  · exact Or.inl (branch_weaken a2056 a2184 ((0,3),false) (by decide +kernel) (by decide +kernel) r465)
  · exact Or.inl (branch_weaken a2056 a2568 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2058 a2568 (by decide +kernel) (by decide +kernel) r467))
  · exact Or.inl (branch_weaken a2056 a2056 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a10248 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r466))
  · exact Or.inl (branch_weaken a2056 a34824 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2184 a34824 (by decide +kernel) (by decide +kernel) r465))
  · exact Or.inl (branch_weaken a2056 a133128 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133128 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2056 a526344 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526344 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2056 a2099208 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2099208 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2056 a8390664 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8390664 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2056 a33556488 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2056 a134219784 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2056 a536872968 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872968 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2056 a2147485704 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485704 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2056 a8589936648 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a34359740424 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740424 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a2056 a137438955528 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2056 a549755815944 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false)}

def a2562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false)}

theorem r629 : RobS (insert first (PHP 5 4)) 3 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2050 a2058 (by decide +kernel) r467)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2050 a2050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a2058 ((0,1),false) (by decide +kernel) (by decide +kernel) r467)
  · exact Or.inl (branch_weaken a2050 a2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2082 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a2050 a2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2178 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a2050 a2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r470))
  · exact Or.inl (branch_weaken a2050 a2050 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a10242 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10242 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a2050 a34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34818 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a2050 a133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a133122 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a2050 a526338 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a526338 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a2050 a2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r500)
  · exact Or.inl (branch_weaken a2050 a8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) r499)
  · exact Or.inl (branch_weaken a2050 a33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a2050 a134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a2050 a536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) r478)
  · exact Or.inl (branch_weaken a2050 a2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) r475)
  · exact Or.inl (branch_weaken a2050 a8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a2050 a34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359740418 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a2050 a137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) r472)
  · exact Or.inl (branch_weaken a2050 a549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) r471)

def a514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false)}

theorem r630 : RobS (insert first (PHP 5 4)) 3 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a514 a522 (by decide +kernel) r470)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a514 a514 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a522 ((0,1),false) (by decide +kernel) (by decide +kernel) r470)
  · exact Or.inl (branch_weaken a514 a546 ((0,2),false) (by decide +kernel) (by decide +kernel) r469)
  · exact Or.inl (branch_weaken a514 a642 ((0,3),false) (by decide +kernel) (by decide +kernel) r468)
  · exact Or.inl (branch_weaken a514 a514 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a2562 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r470))
  · exact Or.inl (branch_weaken a514 a8706 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a546 a8706 (by decide +kernel) (by decide +kernel) r469))
  · exact Or.inl (branch_weaken a514 a33282 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a642 a33282 (by decide +kernel) (by decide +kernel) r468))
  · exact Or.inl (branch_weaken a514 a131586 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a131586 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a514 a524802 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a524802 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a514 a2097666 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2097666 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a514 a8389122 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8389122 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a514 a33554946 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a514 a134218242 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a514 a536871426 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871426 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a514 a2147484162 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484162 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a514 a8589935106 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a514 a34359738882 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34359738882 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a514 a137438953986 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953986 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a514 a549755814402 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) r479))

def a549755813888 : Finset (Literal (Fin 5 × Fin 4)) := {((4,3),false)}

def a549755814400 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,3),false)}

def a549755815936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,3),false)}

def a549755822080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,3),false)}

def a549755846656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,3),false)}

theorem r631 : RobS (insert first (PHP 5 4)) 4 (↑a549755813888 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a549755813888 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813888 a549755813890 (by decide +kernel) r586)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813888 a549755813890 ((0,0),false) (by decide +kernel) (by decide +kernel) r586)
  · exact Or.inl (branch_weaken a549755813888 a549755813896 ((0,1),false) (by decide +kernel) (by decide +kernel) r585)
  · exact Or.inl (branch_weaken a549755813888 a549755813920 ((0,2),false) (by decide +kernel) (by decide +kernel) r575)
  · exact Or.inl (branch_weaken a549755813888 a549755814016 ((0,3),false) (by decide +kernel) (by decide +kernel) r567)
  · exact Or.inl (branch_weaken a549755813888 a549755814400 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755813890 a549755814400 (by decide +kernel) (by decide +kernel) r586))
  · exact Or.inl (branch_weaken a549755813888 a549755815936 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755813896 a549755815936 (by decide +kernel) (by decide +kernel) r585))
  · exact Or.inl (branch_weaken a549755813888 a549755822080 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755813920 a549755822080 (by decide +kernel) (by decide +kernel) r575))
  · exact Or.inl (branch_weaken a549755813888 a549755846656 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755814016 a549755846656 (by decide +kernel) (by decide +kernel) r567))
  · exact Or.inl (branch_weaken a549755813888 a549755944960 ((2,0),false) (by decide +kernel) (by decide +kernel) r549)
  · exact Or.inl (branch_weaken a549755813888 a549756338176 ((2,1),false) (by decide +kernel) (by decide +kernel) r547)
  · exact Or.inl (branch_weaken a549755813888 a549757911040 ((2,2),false) (by decide +kernel) (by decide +kernel) r538)
  · exact Or.inl (branch_weaken a549755813888 a549764202496 ((2,3),false) (by decide +kernel) (by decide +kernel) r529)
  · exact Or.inl (branch_weaken a549755813888 a549789368320 ((3,0),false) (by decide +kernel) (by decide +kernel) r522)
  · exact Or.inl (branch_weaken a549755813888 a549890031616 ((3,1),false) (by decide +kernel) (by decide +kernel) r521)
  · exact Or.inl (branch_weaken a549755813888 a550292684800 ((3,2),false) (by decide +kernel) (by decide +kernel) r511)
  · exact Or.inl (branch_weaken a549755813888 a551903297536 ((3,3),false) (by decide +kernel) (by decide +kernel) r507)
  · exact Or.inl (branch_weaken a549755813888 a558345748480 ((4,0),false) (by decide +kernel) (by decide +kernel) r504)
  · exact Or.inl (branch_weaken a549755813888 a584115552256 ((4,1),false) (by decide +kernel) (by decide +kernel) r502)
  · exact Or.inl (branch_weaken a549755813888 a687194767360 ((4,2),false) (by decide +kernel) (by decide +kernel) r501)
  · exact Or.inl (branch_weaken a549755813888 a549755813888 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953472 : Finset (Literal (Fin 5 × Fin 4)) := {((4,2),false)}

def a137438953984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,2),false)}

def a137438955520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,2),false)}

def a137438961664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,2),false)}

def a137438986240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,2),false)}

theorem r632 : RobS (insert first (PHP 5 4)) 4 (↑a137438953472 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a137438953472 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953472 a137438953474 (by decide +kernel) r588)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953472 a137438953474 ((0,0),false) (by decide +kernel) (by decide +kernel) r588)
  · exact Or.inl (branch_weaken a137438953472 a137438953480 ((0,1),false) (by decide +kernel) (by decide +kernel) r587)
  · exact Or.inl (branch_weaken a137438953472 a137438953504 ((0,2),false) (by decide +kernel) (by decide +kernel) r576)
  · exact Or.inl (branch_weaken a137438953472 a137438953600 ((0,3),false) (by decide +kernel) (by decide +kernel) r568)
  · exact Or.inl (branch_weaken a137438953472 a137438953984 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438953474 a137438953984 (by decide +kernel) (by decide +kernel) r588))
  · exact Or.inl (branch_weaken a137438953472 a137438955520 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438953480 a137438955520 (by decide +kernel) (by decide +kernel) r587))
  · exact Or.inl (branch_weaken a137438953472 a137438961664 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438953504 a137438961664 (by decide +kernel) (by decide +kernel) r576))
  · exact Or.inl (branch_weaken a137438953472 a137438986240 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438953600 a137438986240 (by decide +kernel) (by decide +kernel) r568))
  · exact Or.inl (branch_weaken a137438953472 a137439084544 ((2,0),false) (by decide +kernel) (by decide +kernel) r550)
  · exact Or.inl (branch_weaken a137438953472 a137439477760 ((2,1),false) (by decide +kernel) (by decide +kernel) r548)
  · exact Or.inl (branch_weaken a137438953472 a137441050624 ((2,2),false) (by decide +kernel) (by decide +kernel) r537)
  · exact Or.inl (branch_weaken a137438953472 a137447342080 ((2,3),false) (by decide +kernel) (by decide +kernel) r530)
  · exact Or.inl (branch_weaken a137438953472 a137472507904 ((3,0),false) (by decide +kernel) (by decide +kernel) r526)
  · exact Or.inl (branch_weaken a137438953472 a137573171200 ((3,1),false) (by decide +kernel) (by decide +kernel) r524)
  · exact Or.inl (branch_weaken a137438953472 a137975824384 ((3,2),false) (by decide +kernel) (by decide +kernel) r512)
  · exact Or.inl (branch_weaken a137438953472 a139586437120 ((3,3),false) (by decide +kernel) (by decide +kernel) r508)
  · exact Or.inl (branch_weaken a137438953472 a146028888064 ((4,0),false) (by decide +kernel) (by decide +kernel) r505)
  · exact Or.inl (branch_weaken a137438953472 a171798691840 ((4,1),false) (by decide +kernel) (by decide +kernel) r503)
  · exact Or.inl (branch_weaken a137438953472 a137438953472 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953472 a687194767360 ((4,3),false) (by decide +kernel) (by decide +kernel) r501)

def a34359738368 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false)}

def a34359738880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,1),false)}

def a34359740416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,1),false)}

def a34359746560 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,1),false)}

def a34359771136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,1),false)}

theorem r633 : RobS (insert first (PHP 5 4)) 4 (↑a34359738368 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a34359738368 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34359738368 a34359738370 (by decide +kernel) r592)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34359738368 a34359738370 ((0,0),false) (by decide +kernel) (by decide +kernel) r592)
  · exact Or.inl (branch_weaken a34359738368 a34359738376 ((0,1),false) (by decide +kernel) (by decide +kernel) r589)
  · exact Or.inl (branch_weaken a34359738368 a34359738400 ((0,2),false) (by decide +kernel) (by decide +kernel) r577)
  · exact Or.inl (branch_weaken a34359738368 a34359738496 ((0,3),false) (by decide +kernel) (by decide +kernel) r569)
  · exact Or.inl (branch_weaken a34359738368 a34359738880 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359738370 a34359738880 (by decide +kernel) (by decide +kernel) r592))
  · exact Or.inl (branch_weaken a34359738368 a34359740416 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359738376 a34359740416 (by decide +kernel) (by decide +kernel) r589))
  · exact Or.inl (branch_weaken a34359738368 a34359746560 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359738400 a34359746560 (by decide +kernel) (by decide +kernel) r577))
  · exact Or.inl (branch_weaken a34359738368 a34359771136 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34359738496 a34359771136 (by decide +kernel) (by decide +kernel) r569))
  · exact Or.inl (branch_weaken a34359738368 a34359869440 ((2,0),false) (by decide +kernel) (by decide +kernel) r554)
  · exact Or.inl (branch_weaken a34359738368 a34360262656 ((2,1),false) (by decide +kernel) (by decide +kernel) r551)
  · exact Or.inl (branch_weaken a34359738368 a34361835520 ((2,2),false) (by decide +kernel) (by decide +kernel) r539)
  · exact Or.inl (branch_weaken a34359738368 a34368126976 ((2,3),false) (by decide +kernel) (by decide +kernel) r531)
  · exact Or.inl (branch_weaken a34359738368 a34393292800 ((3,0),false) (by decide +kernel) (by decide +kernel) r528)
  · exact Or.inl (branch_weaken a34359738368 a34493956096 ((3,1),false) (by decide +kernel) (by decide +kernel) r523)
  · exact Or.inl (branch_weaken a34359738368 a34896609280 ((3,2),false) (by decide +kernel) (by decide +kernel) r513)
  · exact Or.inl (branch_weaken a34359738368 a36507222016 ((3,3),false) (by decide +kernel) (by decide +kernel) r509)
  · exact Or.inl (branch_weaken a34359738368 a42949672960 ((4,0),false) (by decide +kernel) (by decide +kernel) r506)
  · exact Or.inl (branch_weaken a34359738368 a34359738368 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34359738368 a171798691840 ((4,2),false) (by decide +kernel) (by decide +kernel) r503)
  · exact Or.inl (branch_weaken a34359738368 a584115552256 ((4,3),false) (by decide +kernel) (by decide +kernel) r502)

def a8589934592 : Finset (Literal (Fin 5 × Fin 4)) := {((4,0),false)}

def a8589935104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((4,0),false)}

def a8589936640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((4,0),false)}

def a8589942784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((4,0),false)}

def a8589967360 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((4,0),false)}

theorem r634 : RobS (insert first (PHP 5 4)) 4 (↑a8589934592 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8589934592 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934592 a8589934594 (by decide +kernel) r590)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934592 a8589934594 ((0,0),false) (by decide +kernel) (by decide +kernel) r590)
  · exact Or.inl (branch_weaken a8589934592 a8589934600 ((0,1),false) (by decide +kernel) (by decide +kernel) r591)
  · exact Or.inl (branch_weaken a8589934592 a8589934624 ((0,2),false) (by decide +kernel) (by decide +kernel) r578)
  · exact Or.inl (branch_weaken a8589934592 a8589934720 ((0,3),false) (by decide +kernel) (by decide +kernel) r570)
  · exact Or.inl (branch_weaken a8589934592 a8589935104 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934594 a8589935104 (by decide +kernel) (by decide +kernel) r590))
  · exact Or.inl (branch_weaken a8589934592 a8589936640 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934600 a8589936640 (by decide +kernel) (by decide +kernel) r591))
  · exact Or.inl (branch_weaken a8589934592 a8589942784 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934624 a8589942784 (by decide +kernel) (by decide +kernel) r578))
  · exact Or.inl (branch_weaken a8589934592 a8589967360 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589934720 a8589967360 (by decide +kernel) (by decide +kernel) r570))
  · exact Or.inl (branch_weaken a8589934592 a8590065664 ((2,0),false) (by decide +kernel) (by decide +kernel) r552)
  · exact Or.inl (branch_weaken a8589934592 a8590458880 ((2,1),false) (by decide +kernel) (by decide +kernel) r553)
  · exact Or.inl (branch_weaken a8589934592 a8592031744 ((2,2),false) (by decide +kernel) (by decide +kernel) r540)
  · exact Or.inl (branch_weaken a8589934592 a8598323200 ((2,3),false) (by decide +kernel) (by decide +kernel) r532)
  · exact Or.inl (branch_weaken a8589934592 a8623489024 ((3,0),false) (by decide +kernel) (by decide +kernel) r525)
  · exact Or.inl (branch_weaken a8589934592 a8724152320 ((3,1),false) (by decide +kernel) (by decide +kernel) r527)
  · exact Or.inl (branch_weaken a8589934592 a9126805504 ((3,2),false) (by decide +kernel) (by decide +kernel) r514)
  · exact Or.inl (branch_weaken a8589934592 a10737418240 ((3,3),false) (by decide +kernel) (by decide +kernel) r510)
  · exact Or.inl (branch_weaken a8589934592 a8589934592 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934592 a42949672960 ((4,1),false) (by decide +kernel) (by decide +kernel) r506)
  · exact Or.inl (branch_weaken a8589934592 a146028888064 ((4,2),false) (by decide +kernel) (by decide +kernel) r505)
  · exact Or.inl (branch_weaken a8589934592 a558345748480 ((4,3),false) (by decide +kernel) (by decide +kernel) r504)

def a2147483648 : Finset (Literal (Fin 5 × Fin 4)) := {((3,3),false)}

def a2147484160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,3),false)}

def a2147485696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,3),false)}

def a2147491840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,3),false)}

def a2147516416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,3),false)}

theorem r635 : RobS (insert first (PHP 5 4)) 4 (↑a2147483648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2147483648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483648 a2147483650 (by decide +kernel) r595)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483648 a2147483650 ((0,0),false) (by decide +kernel) (by decide +kernel) r595)
  · exact Or.inl (branch_weaken a2147483648 a2147483656 ((0,1),false) (by decide +kernel) (by decide +kernel) r594)
  · exact Or.inl (branch_weaken a2147483648 a2147483680 ((0,2),false) (by decide +kernel) (by decide +kernel) r593)
  · exact Or.inl (branch_weaken a2147483648 a2147483776 ((0,3),false) (by decide +kernel) (by decide +kernel) r571)
  · exact Or.inl (branch_weaken a2147483648 a2147484160 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483650 a2147484160 (by decide +kernel) (by decide +kernel) r595))
  · exact Or.inl (branch_weaken a2147483648 a2147485696 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483656 a2147485696 (by decide +kernel) (by decide +kernel) r594))
  · exact Or.inl (branch_weaken a2147483648 a2147491840 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483680 a2147491840 (by decide +kernel) (by decide +kernel) r593))
  · exact Or.inl (branch_weaken a2147483648 a2147516416 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147483776 a2147516416 (by decide +kernel) (by decide +kernel) r571))
  · exact Or.inl (branch_weaken a2147483648 a2147614720 ((2,0),false) (by decide +kernel) (by decide +kernel) r564)
  · exact Or.inl (branch_weaken a2147483648 a2148007936 ((2,1),false) (by decide +kernel) (by decide +kernel) r558)
  · exact Or.inl (branch_weaken a2147483648 a2149580800 ((2,2),false) (by decide +kernel) (by decide +kernel) r556)
  · exact Or.inl (branch_weaken a2147483648 a2155872256 ((2,3),false) (by decide +kernel) (by decide +kernel) r533)
  · exact Or.inl (branch_weaken a2147483648 a2181038080 ((3,0),false) (by decide +kernel) (by decide +kernel) r518)
  · exact Or.inl (branch_weaken a2147483648 a2281701376 ((3,1),false) (by decide +kernel) (by decide +kernel) r516)
  · exact Or.inl (branch_weaken a2147483648 a2684354560 ((3,2),false) (by decide +kernel) (by decide +kernel) r515)
  · exact Or.inl (branch_weaken a2147483648 a2147483648 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483648 a10737418240 ((4,0),false) (by decide +kernel) (by decide +kernel) r510)
  · exact Or.inl (branch_weaken a2147483648 a36507222016 ((4,1),false) (by decide +kernel) (by decide +kernel) r509)
  · exact Or.inl (branch_weaken a2147483648 a139586437120 ((4,2),false) (by decide +kernel) (by decide +kernel) r508)
  · exact Or.inl (branch_weaken a2147483648 a551903297536 ((4,3),false) (by decide +kernel) (by decide +kernel) r507)

def a536870912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false)}

def a536871424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false)}

def a536872960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false)}

def a536879104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false)}

def a536903680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false)}

theorem r636 : RobS (insert first (PHP 5 4)) 4 (↑a536870912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a536870912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870912 a536870914 (by decide +kernel) r603)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870912 a536870914 ((0,0),false) (by decide +kernel) (by decide +kernel) r603)
  · exact Or.inl (branch_weaken a536870912 a536870920 ((0,1),false) (by decide +kernel) (by decide +kernel) r599)
  · exact Or.inl (branch_weaken a536870912 a536870944 ((0,2),false) (by decide +kernel) (by decide +kernel) r596)
  · exact Or.inl (branch_weaken a536870912 a536871040 ((0,3),false) (by decide +kernel) (by decide +kernel) r572)
  · exact Or.inl (branch_weaken a536870912 a536871424 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536870914 a536871424 (by decide +kernel) (by decide +kernel) r603))
  · exact Or.inl (branch_weaken a536870912 a536872960 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536870920 a536872960 (by decide +kernel) (by decide +kernel) r599))
  · exact Or.inl (branch_weaken a536870912 a536879104 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536870944 a536879104 (by decide +kernel) (by decide +kernel) r596))
  · exact Or.inl (branch_weaken a536870912 a536903680 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536871040 a536903680 (by decide +kernel) (by decide +kernel) r572))
  · exact Or.inl (branch_weaken a536870912 a537001984 ((2,0),false) (by decide +kernel) (by decide +kernel) r565)
  · exact Or.inl (branch_weaken a536870912 a537395200 ((2,1),false) (by decide +kernel) (by decide +kernel) r560)
  · exact Or.inl (branch_weaken a536870912 a538968064 ((2,2),false) (by decide +kernel) (by decide +kernel) r555)
  · exact Or.inl (branch_weaken a536870912 a545259520 ((2,3),false) (by decide +kernel) (by decide +kernel) r534)
  · exact Or.inl (branch_weaken a536870912 a570425344 ((3,0),false) (by decide +kernel) (by decide +kernel) r519)
  · exact Or.inl (branch_weaken a536870912 a671088640 ((3,1),false) (by decide +kernel) (by decide +kernel) r517)
  · exact Or.inl (branch_weaken a536870912 a536870912 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870912 a2684354560 ((3,3),false) (by decide +kernel) (by decide +kernel) r515)
  · exact Or.inl (branch_weaken a536870912 a9126805504 ((4,0),false) (by decide +kernel) (by decide +kernel) r514)
  · exact Or.inl (branch_weaken a536870912 a34896609280 ((4,1),false) (by decide +kernel) (by decide +kernel) r513)
  · exact Or.inl (branch_weaken a536870912 a137975824384 ((4,2),false) (by decide +kernel) (by decide +kernel) r512)
  · exact Or.inl (branch_weaken a536870912 a550292684800 ((4,3),false) (by decide +kernel) (by decide +kernel) r511)

def a134217728 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false)}

def a134218240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false)}

def a134219776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false)}

def a134225920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false)}

def a134250496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false)}

theorem r637 : RobS (insert first (PHP 5 4)) 4 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217728 a134217730 (by decide +kernel) r604)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217728 a134217730 ((0,0),false) (by decide +kernel) (by decide +kernel) r604)
  · exact Or.inl (branch_weaken a134217728 a134217736 ((0,1),false) (by decide +kernel) (by decide +kernel) r597)
  · exact Or.inl (branch_weaken a134217728 a134217760 ((0,2),false) (by decide +kernel) (by decide +kernel) r598)
  · exact Or.inl (branch_weaken a134217728 a134217856 ((0,3),false) (by decide +kernel) (by decide +kernel) r573)
  · exact Or.inl (branch_weaken a134217728 a134218240 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217730 a134218240 (by decide +kernel) (by decide +kernel) r604))
  · exact Or.inl (branch_weaken a134217728 a134219776 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217736 a134219776 (by decide +kernel) (by decide +kernel) r597))
  · exact Or.inl (branch_weaken a134217728 a134225920 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217760 a134225920 (by decide +kernel) (by decide +kernel) r598))
  · exact Or.inl (branch_weaken a134217728 a134250496 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217856 a134250496 (by decide +kernel) (by decide +kernel) r573))
  · exact Or.inl (branch_weaken a134217728 a134348800 ((2,0),false) (by decide +kernel) (by decide +kernel) r566)
  · exact Or.inl (branch_weaken a134217728 a134742016 ((2,1),false) (by decide +kernel) (by decide +kernel) r557)
  · exact Or.inl (branch_weaken a134217728 a136314880 ((2,2),false) (by decide +kernel) (by decide +kernel) r559)
  · exact Or.inl (branch_weaken a134217728 a142606336 ((2,3),false) (by decide +kernel) (by decide +kernel) r535)
  · exact Or.inl (branch_weaken a134217728 a167772160 ((3,0),false) (by decide +kernel) (by decide +kernel) r520)
  · exact Or.inl (branch_weaken a134217728 a134217728 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217728 a671088640 ((3,2),false) (by decide +kernel) (by decide +kernel) r517)
  · exact Or.inl (branch_weaken a134217728 a2281701376 ((3,3),false) (by decide +kernel) (by decide +kernel) r516)
  · exact Or.inl (branch_weaken a134217728 a8724152320 ((4,0),false) (by decide +kernel) (by decide +kernel) r527)
  · exact Or.inl (branch_weaken a134217728 a34493956096 ((4,1),false) (by decide +kernel) (by decide +kernel) r523)
  · exact Or.inl (branch_weaken a134217728 a137573171200 ((4,2),false) (by decide +kernel) (by decide +kernel) r524)
  · exact Or.inl (branch_weaken a134217728 a549890031616 ((4,3),false) (by decide +kernel) (by decide +kernel) r521)

def a33554432 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false)}

def a33554944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false)}

def a33556480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false)}

def a33562624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false)}

def a33587200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false)}

theorem r638 : RobS (insert first (PHP 5 4)) 4 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554432 a33554434 (by decide +kernel) r602)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554432 a33554434 ((0,0),false) (by decide +kernel) (by decide +kernel) r602)
  · exact Or.inl (branch_weaken a33554432 a33554440 ((0,1),false) (by decide +kernel) (by decide +kernel) r601)
  · exact Or.inl (branch_weaken a33554432 a33554464 ((0,2),false) (by decide +kernel) (by decide +kernel) r600)
  · exact Or.inl (branch_weaken a33554432 a33554560 ((0,3),false) (by decide +kernel) (by decide +kernel) r574)
  · exact Or.inl (branch_weaken a33554432 a33554944 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554434 a33554944 (by decide +kernel) (by decide +kernel) r602))
  · exact Or.inl (branch_weaken a33554432 a33556480 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554440 a33556480 (by decide +kernel) (by decide +kernel) r601))
  · exact Or.inl (branch_weaken a33554432 a33562624 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554464 a33562624 (by decide +kernel) (by decide +kernel) r600))
  · exact Or.inl (branch_weaken a33554432 a33587200 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554560 a33587200 (by decide +kernel) (by decide +kernel) r574))
  · exact Or.inl (branch_weaken a33554432 a33685504 ((2,0),false) (by decide +kernel) (by decide +kernel) r563)
  · exact Or.inl (branch_weaken a33554432 a34078720 ((2,1),false) (by decide +kernel) (by decide +kernel) r562)
  · exact Or.inl (branch_weaken a33554432 a35651584 ((2,2),false) (by decide +kernel) (by decide +kernel) r561)
  · exact Or.inl (branch_weaken a33554432 a41943040 ((2,3),false) (by decide +kernel) (by decide +kernel) r536)
  · exact Or.inl (branch_weaken a33554432 a33554432 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554432 a167772160 ((3,1),false) (by decide +kernel) (by decide +kernel) r520)
  · exact Or.inl (branch_weaken a33554432 a570425344 ((3,2),false) (by decide +kernel) (by decide +kernel) r519)
  · exact Or.inl (branch_weaken a33554432 a2181038080 ((3,3),false) (by decide +kernel) (by decide +kernel) r518)
  · exact Or.inl (branch_weaken a33554432 a8623489024 ((4,0),false) (by decide +kernel) (by decide +kernel) r525)
  · exact Or.inl (branch_weaken a33554432 a34393292800 ((4,1),false) (by decide +kernel) (by decide +kernel) r528)
  · exact Or.inl (branch_weaken a33554432 a137472507904 ((4,2),false) (by decide +kernel) (by decide +kernel) r526)
  · exact Or.inl (branch_weaken a33554432 a549789368320 ((4,3),false) (by decide +kernel) (by decide +kernel) r522)

def a8388608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false)}

def a8389120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false)}

def a8390656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false)}

def a8396800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false)}

def a8421376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false)}

theorem r639 : RobS (insert first (PHP 5 4)) 4 (↑a8388608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8388608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388608 a8388610 (by decide +kernel) r616)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388608 a8388610 ((0,0),false) (by decide +kernel) (by decide +kernel) r616)
  · exact Or.inl (branch_weaken a8388608 a8388616 ((0,1),false) (by decide +kernel) (by decide +kernel) r615)
  · exact Or.inl (branch_weaken a8388608 a8388640 ((0,2),false) (by decide +kernel) (by decide +kernel) r608)
  · exact Or.inl (branch_weaken a8388608 a8388736 ((0,3),false) (by decide +kernel) (by decide +kernel) r605)
  · exact Or.inl (branch_weaken a8388608 a8389120 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388610 a8389120 (by decide +kernel) (by decide +kernel) r616))
  · exact Or.inl (branch_weaken a8388608 a8390656 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388616 a8390656 (by decide +kernel) (by decide +kernel) r615))
  · exact Or.inl (branch_weaken a8388608 a8396800 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388640 a8396800 (by decide +kernel) (by decide +kernel) r608))
  · exact Or.inl (branch_weaken a8388608 a8421376 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388736 a8421376 (by decide +kernel) (by decide +kernel) r605))
  · exact Or.inl (branch_weaken a8388608 a8519680 ((2,0),false) (by decide +kernel) (by decide +kernel) r544)
  · exact Or.inl (branch_weaken a8388608 a8912896 ((2,1),false) (by decide +kernel) (by decide +kernel) r542)
  · exact Or.inl (branch_weaken a8388608 a10485760 ((2,2),false) (by decide +kernel) (by decide +kernel) r541)
  · exact Or.inl (branch_weaken a8388608 a8388608 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388608 a41943040 ((3,0),false) (by decide +kernel) (by decide +kernel) r536)
  · exact Or.inl (branch_weaken a8388608 a142606336 ((3,1),false) (by decide +kernel) (by decide +kernel) r535)
  · exact Or.inl (branch_weaken a8388608 a545259520 ((3,2),false) (by decide +kernel) (by decide +kernel) r534)
  · exact Or.inl (branch_weaken a8388608 a2155872256 ((3,3),false) (by decide +kernel) (by decide +kernel) r533)
  · exact Or.inl (branch_weaken a8388608 a8598323200 ((4,0),false) (by decide +kernel) (by decide +kernel) r532)
  · exact Or.inl (branch_weaken a8388608 a34368126976 ((4,1),false) (by decide +kernel) (by decide +kernel) r531)
  · exact Or.inl (branch_weaken a8388608 a137447342080 ((4,2),false) (by decide +kernel) (by decide +kernel) r530)
  · exact Or.inl (branch_weaken a8388608 a549764202496 ((4,3),false) (by decide +kernel) (by decide +kernel) r529)

#print axioms r639

end RUPResearch.KernelDominance6
