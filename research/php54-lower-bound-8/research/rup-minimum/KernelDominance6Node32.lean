import KernelDominance6Node31

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a137975824384 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,2),false)}

def a137975824386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,2),false)}

def a137975824392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,2),false)}

def a137975824416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,2),false)}

def a137975824512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,2),false)}

def a137975824896 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,2),false)}

def a137975826432 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,2),false)}

def a137975832576 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,2),false)}

def a137975857152 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,2),false)}

def a137975955456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,2),false)}

def a137976348672 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,2),false)}

def a137977921536 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,2),false)}

def a137977960992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,2),false)}

def a137984212992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,2),false)}

theorem r512 : RobS (insert first (PHP 5 4)) 3 (↑a137975824384 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137975824384 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137975824384 a137975824386 (by decide +kernel) (cube_mono a137975824386 a137977929882 (by decide +kernel) r496))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137975824384 a137975824386 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824386 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137975824384 a137975824392 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824392 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137975824384 a137975824416 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824416 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137975824384 a137975824512 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824512 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137975824384 a137975824896 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824896 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137975824384 a137975826432 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975826432 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137975824384 a137975832576 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975832576 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137975824384 a137975857152 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975857152 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r496)))
  · exact Or.inl (branch_weaken a137975824384 a137975955456 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975955456 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137975824384 a137976348672 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137976348672 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137975824384 a137977921536 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137977921536 a137977929882 (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a137975824384 a137984212992 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137984212992 a137985925152 (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a137975824384 a138009378816 ((3,0),false) (by decide +kernel) (by decide +kernel) r223)
  · exact Or.inl (branch_weaken a137975824384 a138110042112 ((3,1),false) (by decide +kernel) (by decide +kernel) r221)
  · exact Or.inl (branch_weaken a137975824384 a137975824384 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137975824384 a140123308032 ((3,3),false) (by decide +kernel) (by decide +kernel) r210)
  · exact Or.inl (branch_weaken a137975824384 a146565758976 ((4,0),false) (by decide +kernel) (by decide +kernel) r208)
  · exact Or.inl (branch_weaken a137975824384 a172335562752 ((4,1),false) (by decide +kernel) (by decide +kernel) r207)
  · exact Or.inl (branch_weaken a137975824384 a137975824384 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137975824384 a687731638272 ((4,3),false) (by decide +kernel) (by decide +kernel) r206)

def a34896609280 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,1),false)}

def a34896609288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,1),false)}

def a34896609312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,1),false)}

def a34896609792 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,1),false)}

def a34896611328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,1),false)}

def a34896617472 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,1),false)}

def a34896642048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,1),false)}

def a34897133568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,1),false)}

def a34898706432 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,1),false)}

def a34930163712 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,1),false)}

theorem r513 : RobS (insert first (PHP 5 4)) 3 (↑a34896609280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34896609280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34896609280 a34896609282 (by decide +kernel) r356)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34896609280 a34896609282 ((0,0),false) (by decide +kernel) (by decide +kernel) r356)
  · exact Or.inl (branch_weaken a34896609280 a34896609288 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609288 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34896609280 a34896609312 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609312 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34896609280 a34896609408 ((0,3),false) (by decide +kernel) (by decide +kernel) r302)
  · exact Or.inl (branch_weaken a34896609280 a34896609792 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34896609282 a34896609792 (by decide +kernel) (by decide +kernel) r356))
  · exact Or.inl (branch_weaken a34896609280 a34896611328 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896611328 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34896609280 a34896617472 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896617472 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34896609280 a34896642048 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34896609408 a34896642048 (by decide +kernel) (by decide +kernel) r302))
  · exact Or.inl (branch_weaken a34896609280 a34896740352 ((2,0),false) (by decide +kernel) (by decide +kernel) r281)
  · exact Or.inl (branch_weaken a34896609280 a34897133568 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897133568 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34896609280 a34898706432 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898706432 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34896609280 a34904997888 ((2,3),false) (by decide +kernel) (by decide +kernel) r230)
  · exact Or.inl (branch_weaken a34896609280 a34930163712 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163712 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34896609280 a35030827008 ((3,1),false) (by decide +kernel) (by decide +kernel) r222)
  · exact Or.inl (branch_weaken a34896609280 a34896609280 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896609280 a37044092928 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044092928 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a34896609280 a43486543872 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543872 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a34896609280 a34896609280 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896609280 a172335562752 ((4,2),false) (by decide +kernel) (by decide +kernel) r207)
  · exact Or.inl (branch_weaken a34896609280 a584652423168 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423168 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a9126805504 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false)}

def a9126805506 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false)}

def a9126805536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,0),false)}

def a9126806016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,0),false)}

def a9126807552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,0),false)}

def a9126813696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,0),false)}

def a9126838272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,0),false)}

def a9126936576 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,0),false)}

def a9128902656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,0),false)}

def a9261023232 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,0),false)}

theorem r514 : RobS (insert first (PHP 5 4)) 3 (↑a9126805504 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a9126805504 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9126805504 a9126805506 (by decide +kernel) (cube_mono a9126805506 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9126805504 a9126805506 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805506 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a9126805504 a9126805512 ((0,1),false) (by decide +kernel) (by decide +kernel) r355)
  · exact Or.inl (branch_weaken a9126805504 a9126805536 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805536 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a9126805504 a9126805632 ((0,3),false) (by decide +kernel) (by decide +kernel) r303)
  · exact Or.inl (branch_weaken a9126805504 a9126806016 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126806016 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a9126805504 a9126807552 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9126805512 a9126807552 (by decide +kernel) (by decide +kernel) r355))
  · exact Or.inl (branch_weaken a9126805504 a9126813696 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813696 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_41023 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a9126805504 a9126838272 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9126805632 a9126838272 (by decide +kernel) (by decide +kernel) r303))
  · exact Or.inl (branch_weaken a9126805504 a9126936576 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936576 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a9126805504 a9127329792 ((2,1),false) (by decide +kernel) (by decide +kernel) r280)
  · exact Or.inl (branch_weaken a9126805504 a9128902656 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902656 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a9126805504 a9135194112 ((2,3),false) (by decide +kernel) (by decide +kernel) r231)
  · exact Or.inl (branch_weaken a9126805504 a9160359936 ((3,0),false) (by decide +kernel) (by decide +kernel) r225)
  · exact Or.inl (branch_weaken a9126805504 a9261023232 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023232 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a9126805504 a9126805504 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805504 a11274289152 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289152 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a9126805504 a9126805504 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805504 a43486543872 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543872 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a9126805504 a146565758976 ((4,2),false) (by decide +kernel) (by decide +kernel) r208)
  · exact Or.inl (branch_weaken a9126805504 a558882619392 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619392 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2684354560 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false)}

def a2684354562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((3,3),false)}

def a2684354568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false)}

def a2684355072 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((3,3),false)}

def a2684356608 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((3,3),false)}

def a2684362752 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((3,3),false)}

def a2684387328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((3,3),false)}

def a2684485632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false)}

def a2684878848 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false)}

theorem r515 : RobS (insert first (PHP 5 4)) 3 (↑a2684354560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2684354560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2684354560 a2684354562 (by decide +kernel) (cube_mono a2684354562 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2684354560 a2684354562 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354562 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2684354560 a2684354568 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354568 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2684354560 a2684354592 ((0,2),false) (by decide +kernel) (by decide +kernel) r341)
  · exact Or.inl (branch_weaken a2684354560 a2684354688 ((0,3),false) (by decide +kernel) (by decide +kernel) r304)
  · exact Or.inl (branch_weaken a2684354560 a2684355072 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684355072 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2684354560 a2684356608 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684356608 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2684354560 a2684362752 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2684354592 a2684362752 (by decide +kernel) (by decide +kernel) r341))
  · exact Or.inl (branch_weaken a2684354560 a2684387328 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2684354688 a2684387328 (by decide +kernel) (by decide +kernel) r304))
  · exact Or.inl (branch_weaken a2684354560 a2684485632 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684485632 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2684354560 a2684878848 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684878848 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2684354560 a2686451712 ((2,2),false) (by decide +kernel) (by decide +kernel) r262)
  · exact Or.inl (branch_weaken a2684354560 a2692743168 ((2,3),false) (by decide +kernel) (by decide +kernel) r232)
  · exact Or.inl (branch_weaken a2684354560 a37145282568 ((3,0),false) (by decide +kernel) (by decide +kernel) r480)
  · exact Or.inl (branch_weaken a2684354560 a11425415682 ((3,1),false) (by decide +kernel) (by decide +kernel) r481)
  · exact Or.inl (branch_weaken a2684354560 a2684354560 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354560 a2684354560 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354560 a11274289152 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289152 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2684354560 a37044092928 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044092928 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2684354560 a140123308032 ((4,2),false) (by decide +kernel) (by decide +kernel) r210)
  · exact Or.inl (branch_weaken a2684354560 a552440168448 ((4,3),false) (by decide +kernel) (by decide +kernel) r209)

def a2281701376 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false)}

def a2281701378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false)}

def a2281701408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false)}

def a2281701888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false)}

def a2281703424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false)}

def a2281709568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false)}

def a2281734144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false)}

def a2281832448 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false)}

def a2283798528 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false)}

theorem r516 : RobS (insert first (PHP 5 4)) 3 (↑a2281701376 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2281701376 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701376 a2281701378 (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701376 a2281701378 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2281701376 a2281701384 ((0,1),false) (by decide +kernel) (by decide +kernel) r342)
  · exact Or.inl (branch_weaken a2281701376 a2281701408 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701408 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2281701504 ((0,3),false) (by decide +kernel) (by decide +kernel) r305)
  · exact Or.inl (branch_weaken a2281701376 a2281701888 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701888 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2281701376 a2281703424 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2281701384 a2281703424 (by decide +kernel) (by decide +kernel) r342))
  · exact Or.inl (branch_weaken a2281701376 a2281709568 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281709568 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2281734144 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2281701504 a2281734144 (by decide +kernel) (by decide +kernel) r305))
  · exact Or.inl (branch_weaken a2281701376 a2281832448 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281832448 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2281701376 a2282225664 ((2,1),false) (by decide +kernel) (by decide +kernel) r263)
  · exact Or.inl (branch_weaken a2281701376 a2283798528 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2283798528 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a2290089984 ((2,3),false) (by decide +kernel) (by decide +kernel) r233)
  · exact Or.inl (branch_weaken a2281701376 a140024750112 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2281701376 a2281701376 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701376 a11425415682 ((3,2),false) (by decide +kernel) (by decide +kernel) r481)
  · exact Or.inl (branch_weaken a2281701376 a2281701376 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701376 a10871635968 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635968 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a2281701376 a36641439744 ((4,1),false) (by decide +kernel) (by decide +kernel) r219)
  · exact Or.inl (branch_weaken a2281701376 a139720654848 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654848 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2281701376 a552037515264 ((4,3),false) (by decide +kernel) (by decide +kernel) r211)

def a671088640 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false)}

def a671088642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false)}

def a671088768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false)}

def a671089152 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,2),false)}

def a671090688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,2),false)}

def a671096832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,2),false)}

def a671121408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,2),false)}

def a671219712 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false)}

def a679477248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false)}

theorem r517 : RobS (insert first (PHP 5 4)) 3 (↑a671088640 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a671088640 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088640 a671088642 (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088640 a671088642 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a671088640 a671088648 ((0,1),false) (by decide +kernel) (by decide +kernel) r344)
  · exact Or.inl (branch_weaken a671088640 a671088672 ((0,2),false) (by decide +kernel) (by decide +kernel) r343)
  · exact Or.inl (branch_weaken a671088640 a671088768 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a671088640 a671089152 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671089152 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a671088640 a671090688 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a671088648 a671090688 (by decide +kernel) (by decide +kernel) r344))
  · exact Or.inl (branch_weaken a671088640 a671096832 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a671088672 a671096832 (by decide +kernel) (by decide +kernel) r343))
  · exact Or.inl (branch_weaken a671088640 a671121408 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a671121408 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a671088640 a671219712 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a671219712 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a671088640 a671612928 ((2,1),false) (by decide +kernel) (by decide +kernel) r265)
  · exact Or.inl (branch_weaken a671088640 a673185792 ((2,2),false) (by decide +kernel) (by decide +kernel) r264)
  · exact Or.inl (branch_weaken a671088640 a679477248 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a679477248 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a671088640 a551542620288 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a671088640 a671088640 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088640 a671088640 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088640 a11425415682 ((3,3),false) (by decide +kernel) (by decide +kernel) r481)
  · exact Or.inl (branch_weaken a671088640 a9261023232 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023232 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a671088640 a35030827008 ((4,1),false) (by decide +kernel) (by decide +kernel) r222)
  · exact Or.inl (branch_weaken a671088640 a138110042112 ((4,2),false) (by decide +kernel) (by decide +kernel) r221)
  · exact Or.inl (branch_weaken a671088640 a550426902528 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902528 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a2181038080 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false)}

def a2181038088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false)}

def a2181038112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false)}

def a2181038592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false)}

def a2181040128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false)}

def a2181046272 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false)}

def a2181070848 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false)}

def a2181562368 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false)}

def a2183135232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false)}

theorem r518 : RobS (insert first (PHP 5 4)) 3 (↑a2181038080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2181038080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038080 a2181038082 (by decide +kernel) r351)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038080 a2181038082 ((0,0),false) (by decide +kernel) (by decide +kernel) r351)
  · exact Or.inl (branch_weaken a2181038080 a2181038088 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2181038080 a2181038112 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038112 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2181038208 ((0,3),false) (by decide +kernel) (by decide +kernel) r306)
  · exact Or.inl (branch_weaken a2181038080 a2181038592 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2181038082 a2181038592 (by decide +kernel) (by decide +kernel) r351))
  · exact Or.inl (branch_weaken a2181038080 a2181040128 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181040128 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2181038080 a2181046272 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181046272 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2181070848 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2181038208 a2181070848 (by decide +kernel) (by decide +kernel) r306))
  · exact Or.inl (branch_weaken a2181038080 a2181169152 ((2,0),false) (by decide +kernel) (by decide +kernel) r276)
  · exact Or.inl (branch_weaken a2181038080 a2181562368 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181562368 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2181038080 a2183135232 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2183135232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a2189426688 ((2,3),false) (by decide +kernel) (by decide +kernel) r234)
  · exact Or.inl (branch_weaken a2181038080 a2181038080 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038080 a140024750112 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a2181038080 a37145282568 ((3,2),false) (by decide +kernel) (by decide +kernel) r480)
  · exact Or.inl (branch_weaken a2181038080 a2181038080 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038080 a10770972672 ((4,0),false) (by decide +kernel) (by decide +kernel) r220)
  · exact Or.inl (branch_weaken a2181038080 a36540776448 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776448 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a2181038080 a139619991552 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991552 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2181038080 a551936851968 ((4,3),false) (by decide +kernel) (by decide +kernel) r212)

def a570425344 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false)}

def a570425352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false)}

def a570425472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false)}

def a570425856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,2),false)}

def a570427392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,2),false)}

def a570433536 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,2),false)}

def a570458112 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,2),false)}

def a570949632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false)}

def a578813952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false)}

theorem r519 : RobS (insert first (PHP 5 4)) 3 (↑a570425344 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a570425344 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570425344 a570425346 (by decide +kernel) r358)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570425344 a570425346 ((0,0),false) (by decide +kernel) (by decide +kernel) r358)
  · exact Or.inl (branch_weaken a570425344 a570425352 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425352 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a570425344 a570425376 ((0,2),false) (by decide +kernel) (by decide +kernel) r345)
  · exact Or.inl (branch_weaken a570425344 a570425472 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425472 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a570425344 a570425856 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a570425346 a570425856 (by decide +kernel) (by decide +kernel) r358))
  · exact Or.inl (branch_weaken a570425344 a570427392 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427392 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a570425344 a570433536 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a570425376 a570433536 (by decide +kernel) (by decide +kernel) r345))
  · exact Or.inl (branch_weaken a570425344 a570458112 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458112 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a570425344 a570556416 ((2,0),false) (by decide +kernel) (by decide +kernel) r283)
  · exact Or.inl (branch_weaken a570425344 a570949632 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949632 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a570425344 a572522496 ((2,2),false) (by decide +kernel) (by decide +kernel) r266)
  · exact Or.inl (branch_weaken a570425344 a578813952 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813952 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a570425344 a570425344 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425344 a551542620288 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a570425344 a570425344 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425344 a37145282568 ((3,3),false) (by decide +kernel) (by decide +kernel) r480)
  · exact Or.inl (branch_weaken a570425344 a9160359936 ((4,0),false) (by decide +kernel) (by decide +kernel) r225)
  · exact Or.inl (branch_weaken a570425344 a34930163712 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163712 a37145282568 (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a570425344 a138009378816 ((4,2),false) (by decide +kernel) (by decide +kernel) r223)
  · exact Or.inl (branch_weaken a570425344 a550326239232 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239232 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a167772160 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false)}

def a167772192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,1),false)}

def a167772288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,1),false)}

def a167772672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,1),false)}

def a167774208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,1),false)}

def a167780352 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,1),false)}

def a167804928 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,1),false)}

def a169869312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,1),false)}

def a176160768 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,1),false)}

def a137606725632 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,2),false)}

def a549923586048 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,3),false)}

theorem r520 : RobS (insert first (PHP 5 4)) 3 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a167772160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772160 a167772162 (by decide +kernel) r359)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772160 a167772162 ((0,0),false) (by decide +kernel) (by decide +kernel) r359)
  · exact Or.inl (branch_weaken a167772160 a167772168 ((0,1),false) (by decide +kernel) (by decide +kernel) r346)
  · exact Or.inl (branch_weaken a167772160 a167772192 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772288 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772288 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772672 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772162 a167772672 (by decide +kernel) (by decide +kernel) r359))
  · exact Or.inl (branch_weaken a167772160 a167774208 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a167772168 a167774208 (by decide +kernel) (by decide +kernel) r346))
  · exact Or.inl (branch_weaken a167772160 a167780352 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167804928 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167903232 ((2,0),false) (by decide +kernel) (by decide +kernel) r284)
  · exact Or.inl (branch_weaken a167772160 a168296448 ((2,1),false) (by decide +kernel) (by decide +kernel) r267)
  · exact Or.inl (branch_weaken a167772160 a169869312 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869312 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a176160768 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160768 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a167772160 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772160 a551542620288 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a167772160 a140024750112 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35)))
  · exact Or.inl (branch_weaken a167772160 a8757706752 ((4,0),false) (by decide +kernel) (by decide +kernel) r226)
  · exact Or.inl (branch_weaken a167772160 a34527510528 ((4,1),false) (by decide +kernel) (by decide +kernel) r224)
  · exact Or.inl (branch_weaken a167772160 a137606725632 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a167772160 a549923586048 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a549890031616 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,3),false)}

def a549890031624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,3),false)}

def a549890031744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,3),false)}

def a549890032128 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,3),false)}

def a549890033664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,3),false)}

def a549890039808 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,3),false)}

def a549890064384 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,3),false)}

def a549890555904 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,3),false)}

def a549898420224 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,3),false)}

theorem r521 : RobS (insert first (PHP 5 4)) 3 (↑a549890031616 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549890031616 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890031616 a549890031618 (by decide +kernel) r360)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890031616 a549890031618 ((0,0),false) (by decide +kernel) (by decide +kernel) r360)
  · exact Or.inl (branch_weaken a549890031616 a549890031624 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890031648 ((0,2),false) (by decide +kernel) (by decide +kernel) r347)
  · exact Or.inl (branch_weaken a549890031616 a549890031744 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031744 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890032128 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549890031618 a549890032128 (by decide +kernel) (by decide +kernel) r360))
  · exact Or.inl (branch_weaken a549890031616 a549890033664 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033664 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890039808 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549890031648 a549890039808 (by decide +kernel) (by decide +kernel) r347))
  · exact Or.inl (branch_weaken a549890031616 a549890064384 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064384 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890162688 ((2,0),false) (by decide +kernel) (by decide +kernel) r285)
  · exact Or.inl (branch_weaken a549890031616 a549890555904 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555904 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549892128768 ((2,2),false) (by decide +kernel) (by decide +kernel) r272)
  · exact Or.inl (branch_weaken a549890031616 a549898420224 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420224 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549923586048 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890031616 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031616 a550426902528 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902528 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a552037515264 ((3,3),false) (by decide +kernel) (by decide +kernel) r211)
  · exact Or.inl (branch_weaken a549890031616 a558479966208 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a584249769984 ((4,1),false) (by decide +kernel) (by decide +kernel) r213)
  · exact Or.inl (branch_weaken a549890031616 a687328985088 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985088 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549890031616 a549890031616 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789368320 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,3),false)}

def a549789368322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,3),false)}

def a549789368448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,3),false)}

def a549789368832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,3),false)}

def a549789370368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,3),false)}

def a549789376512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,3),false)}

def a549789401088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,3),false)}

def a549789499392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,3),false)}

def a549797756928 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,3),false)}

theorem r522 : RobS (insert first (PHP 5 4)) 3 (↑a549789368320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549789368320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789368320 a549789368322 (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789368320 a549789368322 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549789368320 a549789368328 ((0,1),false) (by decide +kernel) (by decide +kernel) r350)
  · exact Or.inl (branch_weaken a549789368320 a549789368352 ((0,2),false) (by decide +kernel) (by decide +kernel) r349)
  · exact Or.inl (branch_weaken a549789368320 a549789368448 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368448 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789368832 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368832 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549789368320 a549789370368 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549789368328 a549789370368 (by decide +kernel) (by decide +kernel) r350))
  · exact Or.inl (branch_weaken a549789368320 a549789376512 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549789368352 a549789376512 (by decide +kernel) (by decide +kernel) r349))
  · exact Or.inl (branch_weaken a549789368320 a549789401088 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789401088 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_31024 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789499392 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789499392 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549789368320 a549789892608 ((2,1),false) (by decide +kernel) (by decide +kernel) r275)
  · exact Or.inl (branch_weaken a549789368320 a549791465472 ((2,2),false) (by decide +kernel) (by decide +kernel) r274)
  · exact Or.inl (branch_weaken a549789368320 a549797756928 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797756928 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a549789368320 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789368320 a549923586048 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586048 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a550326239232 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239232 a551542620288 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 2 (↑a551542620288) (by decide +kernel) (transport p5_30124 p4_0123 a551911719018 a551542620288 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549789368320 a551936851968 ((3,3),false) (by decide +kernel) (by decide +kernel) r212)
  · exact Or.inl (branch_weaken a549789368320 a558379302912 ((4,0),false) (by decide +kernel) (by decide +kernel) r215)
  · exact Or.inl (branch_weaken a549789368320 a584149106688 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106688 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549789368320 a687228321792 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321792 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a549789368320 a549789368320 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a34493956096 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false)}

def a34493956098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false)}

def a34493956104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,1),false)}

def a34493956128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,1),false)}

def a34493956224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,1),false)}

def a34493956608 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,1),false)}

def a34493958144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,1),false)}

def a34493964288 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,1),false)}

def a34493988864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,1),false)}

def a34494087168 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false)}

def a34494480384 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,1),false)}

def a34494522888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false)}

def a34496053248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,1),false)}

def a34502344704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,1),false)}

theorem r523 : RobS (insert first (PHP 5 4)) 3 (↑a34493956096 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a34493956096 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34493956096 a34493956098 (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) r497))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34493956096 a34493956098 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956098 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34493956096 a34493956104 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956104 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34493956096 a34493956128 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956128 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34493956096 a34493956224 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956224 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34493956096 a34493956608 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956608 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34493956096 a34493958144 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493958144 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34493956096 a34493964288 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493964288 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34493956096 a34493988864 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493988864 a34494522888 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494482598 a34494522888 (by decide +kernel) (by decide +kernel) r497)))
  · exact Or.inl (branch_weaken a34493956096 a34494087168 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494087168 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34493956096 a34494480384 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34494480384 a34494482598 (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a34493956096 a34496053248 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34496053248 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34493956096 a34502344704 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502344704 a34504837128 (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a34493956096 a34527510528 ((3,0),false) (by decide +kernel) (by decide +kernel) r224)
  · exact Or.inl (branch_weaken a34493956096 a34493956096 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34493956096 a35030827008 ((3,2),false) (by decide +kernel) (by decide +kernel) r222)
  · exact Or.inl (branch_weaken a34493956096 a36641439744 ((3,3),false) (by decide +kernel) (by decide +kernel) r219)
  · exact Or.inl (branch_weaken a34493956096 a43083890688 ((4,0),false) (by decide +kernel) (by decide +kernel) r217)
  · exact Or.inl (branch_weaken a34493956096 a34493956096 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34493956096 a171932909568 ((4,2),false) (by decide +kernel) (by decide +kernel) r214)
  · exact Or.inl (branch_weaken a34493956096 a584249769984 ((4,3),false) (by decide +kernel) (by decide +kernel) r213)

def a137573171200 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,2),false)}

def a137573171208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,2),false)}

def a137573171232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,2),false)}

def a137573171712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,2),false)}

def a137573173248 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,2),false)}

def a137573179392 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,2),false)}

def a137573203968 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,2),false)}

def a137573695488 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,2),false)}

def a137575268352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,2),false)}

theorem r524 : RobS (insert first (PHP 5 4)) 3 (↑a137573171200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137573171200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171200 a137573171202 (by decide +kernel) r361)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171200 a137573171202 ((0,0),false) (by decide +kernel) (by decide +kernel) r361)
  · exact Or.inl (branch_weaken a137573171200 a137573171208 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573171232 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573171328 ((0,3),false) (by decide +kernel) (by decide +kernel) r307)
  · exact Or.inl (branch_weaken a137573171200 a137573171712 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573171202 a137573171712 (by decide +kernel) (by decide +kernel) r361))
  · exact Or.inl (branch_weaken a137573171200 a137573173248 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173248 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573179392 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179392 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573203968 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137573171328 a137573203968 (by decide +kernel) (by decide +kernel) r307))
  · exact Or.inl (branch_weaken a137573171200 a137573302272 ((2,0),false) (by decide +kernel) (by decide +kernel) r286)
  · exact Or.inl (branch_weaken a137573171200 a137573695488 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695488 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137575268352 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268352 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137581559808 ((2,3),false) (by decide +kernel) (by decide +kernel) r235)
  · exact Or.inl (branch_weaken a137573171200 a137606725632 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a137573171200 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171200 a138110042112 ((3,2),false) (by decide +kernel) (by decide +kernel) r221)
  · exact Or.inl (branch_weaken a137573171200 a139720654848 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654848 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a146163105792 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105792 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137573171200 a171932909568 ((4,1),false) (by decide +kernel) (by decide +kernel) r214)
  · exact Or.inl (branch_weaken a137573171200 a137573171200 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171200 a687328985088 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985088 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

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

def a8623663362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false)}

def a8624013312 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false)}

def a8625586176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false)}

def a8631877632 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false)}

theorem r525 : RobS (insert first (PHP 5 4)) 3 (↑a8623489024 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8623489024 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8623489024 a8623489026 (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8623489024 a8623489026 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8623489024 a8623489032 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8623489024 a8623489056 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489056 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8623489024 a8623489152 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489152 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8623489024 a8623489536 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489536 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8623489024 a8623491072 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623491072 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8623489024 a8623497216 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623497216 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8623489024 a8623521792 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623521792 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r498)))
  · exact Or.inl (branch_weaken a8623489024 a8623620096 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623620096 a8623620777 (by decide +kernel) r498))
  · exact Or.inl (branch_weaken a8623489024 a8624013312 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624013312 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8623489024 a8625586176 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625586176 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8623489024 a8631877632 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8631877632 a8634565122 (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a8623489024 a8623489024 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623489024 a8757706752 ((3,1),false) (by decide +kernel) (by decide +kernel) r226)
  · exact Or.inl (branch_weaken a8623489024 a9160359936 ((3,2),false) (by decide +kernel) (by decide +kernel) r225)
  · exact Or.inl (branch_weaken a8623489024 a10770972672 ((3,3),false) (by decide +kernel) (by decide +kernel) r220)
  · exact Or.inl (branch_weaken a8623489024 a8623489024 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8623489024 a42983227392 ((4,1),false) (by decide +kernel) (by decide +kernel) r218)
  · exact Or.inl (branch_weaken a8623489024 a146062442496 ((4,2),false) (by decide +kernel) (by decide +kernel) r216)
  · exact Or.inl (branch_weaken a8623489024 a558379302912 ((4,3),false) (by decide +kernel) (by decide +kernel) r215)

def a137472507904 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,2),false)}

def a137472507906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,2),false)}

def a137472507936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,2),false)}

def a137472508416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,2),false)}

def a137472509952 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,2),false)}

def a137472516096 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,2),false)}

def a137472540672 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,2),false)}

def a137472638976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,2),false)}

def a137474605056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,2),false)}

theorem r526 : RobS (insert first (PHP 5 4)) 3 (↑a137472507904 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137472507904 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472507904 a137472507906 (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) r479))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472507904 a137472507906 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137472507904 a137472507912 ((0,1),false) (by decide +kernel) (by decide +kernel) r357)
  · exact Or.inl (branch_weaken a137472507904 a137472507936 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507936 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137472507904 a137472508032 ((0,3),false) (by decide +kernel) (by decide +kernel) r308)
  · exact Or.inl (branch_weaken a137472507904 a137472508416 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508416 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137472507904 a137472509952 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137472507912 a137472509952 (by decide +kernel) (by decide +kernel) r357))
  · exact Or.inl (branch_weaken a137472507904 a137472516096 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516096 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_31024 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137472507904 a137472540672 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137472508032 a137472540672 (by decide +kernel) (by decide +kernel) r308))
  · exact Or.inl (branch_weaken a137472507904 a137472638976 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638976 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137472507904 a137473032192 ((2,1),false) (by decide +kernel) (by decide +kernel) r282)
  · exact Or.inl (branch_weaken a137472507904 a137474605056 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605056 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137472507904 a137480896512 ((2,3),false) (by decide +kernel) (by decide +kernel) r236)
  · exact Or.inl (branch_weaken a137472507904 a137472507904 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507904 a137606725632 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725632 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137472507904 a138009378816 ((3,2),false) (by decide +kernel) (by decide +kernel) r223)
  · exact Or.inl (branch_weaken a137472507904 a139619991552 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991552 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137472507904 a146062442496 ((4,0),false) (by decide +kernel) (by decide +kernel) r216)
  · exact Or.inl (branch_weaken a137472507904 a171832246272 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246272 a725883159042 (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a137472507904 a137472507904 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507904 a687228321792 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321792 a725883159042 (by decide +kernel) r479))

def a8724152320 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false)}

def a8724152322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false)}

def a8724152328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,0),false)}

def a8724152832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,0),false)}

def a8724154368 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,0),false)}

def a8724160512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,0),false)}

def a8724185088 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,0),false)}

def a8724283392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false)}

def a8724676608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,0),false)}

theorem r527 : RobS (insert first (PHP 5 4)) 3 (↑a8724152320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8724152320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8724152320 a8724152322 (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) r481))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8724152320 a8724152322 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8724152320 a8724152328 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8724152320 a8724152352 ((0,2),false) (by decide +kernel) (by decide +kernel) r352)
  · exact Or.inl (branch_weaken a8724152320 a8724152448 ((0,3),false) (by decide +kernel) (by decide +kernel) r309)
  · exact Or.inl (branch_weaken a8724152320 a8724152832 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152832 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8724152320 a8724154368 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724154368 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_41023 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8724152320 a8724160512 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8724152352 a8724160512 (by decide +kernel) (by decide +kernel) r352))
  · exact Or.inl (branch_weaken a8724152320 a8724185088 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8724152448 a8724185088 (by decide +kernel) (by decide +kernel) r309))
  · exact Or.inl (branch_weaken a8724152320 a8724283392 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283392 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8724152320 a8724676608 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676608 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8724152320 a8726249472 ((2,2),false) (by decide +kernel) (by decide +kernel) r277)
  · exact Or.inl (branch_weaken a8724152320 a8732540928 ((2,3),false) (by decide +kernel) (by decide +kernel) r237)
  · exact Or.inl (branch_weaken a8724152320 a8757706752 ((3,0),false) (by decide +kernel) (by decide +kernel) r226)
  · exact Or.inl (branch_weaken a8724152320 a8724152320 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152320 a9261023232 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023232 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8724152320 a10871635968 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871635968 a11425415682 (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a8724152320 a8724152320 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152320 a43083890688 ((4,1),false) (by decide +kernel) (by decide +kernel) r217)
  · exact Or.inl (branch_weaken a8724152320 a146163105792 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105792 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a8724152320 a558479966208 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966208 a713099315208 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 2 (↑a713099315208) (by decide +kernel) (transport p5_40123 p4_0231 a551911719018 a713099315208 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r527

end RUPResearch.KernelDominance6
