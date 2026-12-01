import KernelDominance6Node1

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a9127329920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127330432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127331968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127338112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127362688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127460992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a9129427072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,2),false),((4,0),false)}

def a9135718528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9160884352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9261547648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false)}

def a11274813568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a43487068288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a146566283392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a558883143808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r32 : RobS (insert first (PHP 5 4)) 1 (↑a9127329920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9127329920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9127329920 a9127329922 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127329922) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_0312 RUPResearch.KernelBase.u2149581322 a9127329922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9127329920 a9127329922 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127329922) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_0312 RUPResearch.KernelBase.u2149581322 a9127329922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329928 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127329928) ((2,3),true) ((3,3),true) (good_php_transport p5_02431 p4_1302 RUPResearch.KernelBase.u2149581322 a9127329928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329952 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127329952) ((2,3),true) ((3,3),true) (good_php_transport p5_03421 p4_2301 RUPResearch.KernelBase.u2149581322 a9127329952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329920 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329920 a9127330432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127330432) ((2,3),true) ((3,3),true) (good_php_transport p5_14230 p4_0123 RUPResearch.KernelBase.u550293209602 a9127330432 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127331968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127331968) ((2,3),true) ((3,3),true) (good_php_transport p5_12430 p4_1023 RUPResearch.KernelBase.u550293209602 a9127331968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127338112 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127338112) ((2,3),true) ((3,3),true) (good_php_transport p5_13420 p4_2013 RUPResearch.KernelBase.u550293209602 a9127338112 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127362688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127362688) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u550293209602 a9127362688 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127460992 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127460992) ((2,3),true) ((3,3),true) (good_php_transport p5_24301 p4_0123 RUPResearch.KernelBase.u2149581322 a9127460992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329920 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329920 a9129427072 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9129427072) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2103 RUPResearch.KernelBase.u2149581322 a9129427072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9135718528 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135718528) ((3,3),true) ((4,1),true) (good_php_transport p5_20431 p4_3102 RUPResearch.KernelBase.u2149581322 a9135718528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9160884352 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160884352) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_0213 RUPResearch.KernelBase.u2149581322 a9160884352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9261547648 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261547648) ((2,3),true) ((3,3),true) (good_php_transport p5_32401 p4_1203 RUPResearch.KernelBase.u2149581322 a9261547648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329920 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329920 a11274813568 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274813568) ((2,3),true) ((4,1),true) (good_php_transport p5_30421 p4_3201 RUPResearch.KernelBase.u2149581322 a11274813568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329920 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329920 a43487068288 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43487068288) ((2,3),true) ((3,3),true) (good_php_transport p5_42301 p4_1023 RUPResearch.KernelBase.u2149581322 a43487068288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a146566283392 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146566283392) ((2,3),true) ((3,3),true) (good_php_transport p5_43201 p4_2013 RUPResearch.KernelBase.u2149581322 a146566283392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a558883143808 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558883143808) ((2,3),true) ((3,3),true) (good_php_transport p5_40231 p4_3012 RUPResearch.KernelBase.u2149581322 a558883143808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34896740480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896740482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896740488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896740512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896740992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896742528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896748672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,2),false),((4,1),false)}

def a34896773248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,2),false),((4,1),false)}

def a34897264768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,2),false),((4,1),false)}

def a34898837632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,2),false),((4,1),false)}

def a34905129088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,2),false),((4,1),false)}

def a34930294912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,2),false),((4,1),false)}

def a35030958208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,2),false),((4,1),false)}

def a37044224128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((3,3),false),((4,1),false)}

def a43486675072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a172335693952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,1),false),((4,2),false)}

def a584652554368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,2),false),((4,1),false),((4,3),false)}

theorem r33 : RobS (insert first (PHP 5 4)) 1 (↑a34896740480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34896740480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34896740480 a34896740482 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896740482) ((2,3),true) ((3,3),true) (good_php_transport p5_02431 p4_0312 RUPResearch.KernelBase.u2149581322 a34896740482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34896740480 a34896740482 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896740482) ((2,3),true) ((3,3),true) (good_php_transport p5_02431 p4_0312 RUPResearch.KernelBase.u2149581322 a34896740482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896740488 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896740488) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_1302 RUPResearch.KernelBase.u2149581322 a34896740488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896740512 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896740512) ((2,3),true) ((3,3),true) (good_php_transport p5_03241 p4_2301 RUPResearch.KernelBase.u2149581322 a34896740512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896740480 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896740480 a34896740992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896740992) ((2,3),true) ((3,3),true) (good_php_transport p5_12430 p4_0123 RUPResearch.KernelBase.u550293209602 a34896740992 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896742528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896742528) ((2,3),true) ((3,3),true) (good_php_transport p5_14230 p4_1023 RUPResearch.KernelBase.u550293209602 a34896742528 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896748672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896748672) ((2,3),true) ((3,3),true) (good_php_transport p5_13240 p4_2013 RUPResearch.KernelBase.u550293209602 a34896748672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896773248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34896773248) ((2,3),true) ((3,3),true) (good_php_transport p5_01243 p4_3012 RUPResearch.KernelBase.u550293209602 a34896773248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896740480 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896740480 a34897264768 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34897264768) ((2,3),true) ((3,3),true) (good_php_transport p5_24301 p4_1023 RUPResearch.KernelBase.u2149581322 a34897264768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34898837632 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34898837632) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2013 RUPResearch.KernelBase.u2149581322 a34898837632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34905129088 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34905129088) ((3,3),true) ((4,2),true) (good_php_transport p5_20431 p4_3012 RUPResearch.KernelBase.u2149581322 a34905129088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34930294912 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34930294912) ((2,3),true) ((3,3),true) (good_php_transport p5_32401 p4_0213 RUPResearch.KernelBase.u2149581322 a34930294912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a35030958208 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35030958208) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_1203 RUPResearch.KernelBase.u2149581322 a35030958208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896740480 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896740480 a37044224128 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37044224128) ((2,3),true) ((4,2),true) (good_php_transport p5_30241 p4_3201 RUPResearch.KernelBase.u2149581322 a37044224128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a43486675072 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43486675072) ((2,3),true) ((3,3),true) (good_php_transport p5_42301 p4_0123 RUPResearch.KernelBase.u2149581322 a43486675072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a34896740480 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896740480 a172335693952 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172335693952) ((2,3),true) ((3,3),true) (good_php_transport p5_43201 p4_2103 RUPResearch.KernelBase.u2149581322 a172335693952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34896740480 a584652554368 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652554368) ((2,3),true) ((3,3),true) (good_php_transport p5_40231 p4_3102 RUPResearch.KernelBase.u2149581322 a584652554368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137473032320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473034368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473040512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473065088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473163392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137475129472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,0),false),((4,2),false)}

def a137481420928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137607250048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a138009903232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a139620515968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a146062966912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a171832770688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,1),false),((4,2),false)}

def a687228846208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r34 : RobS (insert first (PHP 5 4)) 1 (↑a137473032320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137473032320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137473032320 a137473032322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032322) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0312 RUPResearch.KernelBase.u2149581322 a137473032322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137473032320 a137473032322 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032322) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0312 RUPResearch.KernelBase.u2149581322 a137473032322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032328 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032328) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_1302 RUPResearch.KernelBase.u2149581322 a137473032328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032352 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032352) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_2301 RUPResearch.KernelBase.u2149581322 a137473032352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137473032832 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032832) ((2,3),true) ((3,2),true) (good_php_transport p5_13240 p4_0123 RUPResearch.KernelBase.u550293209602 a137473032832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473034368 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473034368) ((2,3),true) ((3,2),true) (good_php_transport p5_12340 p4_1023 RUPResearch.KernelBase.u550293209602 a137473034368 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473040512 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473040512) ((2,3),true) ((3,2),true) (good_php_transport p5_14320 p4_2013 RUPResearch.KernelBase.u550293209602 a137473040512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473065088 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473065088) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u550293209602 a137473065088 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473163392 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473163392) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u2149581322 a137473163392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137475129472 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137475129472) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_2103 RUPResearch.KernelBase.u2149581322 a137475129472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137481420928 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481420928) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_3102 RUPResearch.KernelBase.u2149581322 a137481420928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137607250048 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137607250048) ((2,3),true) ((3,2),true) (good_php_transport p5_32401 p4_1023 RUPResearch.KernelBase.u2149581322 a137607250048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a138009903232 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138009903232) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u2149581322 a138009903232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a139620515968 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620515968) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_3012 RUPResearch.KernelBase.u2149581322 a139620515968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a146062966912 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062966912) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_0213 RUPResearch.KernelBase.u2149581322 a146062966912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a171832770688 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171832770688) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_1203 RUPResearch.KernelBase.u2149581322 a171832770688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a687228846208 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228846208) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_3201 RUPResearch.KernelBase.u2149581322 a687228846208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137573302400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573304448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573310592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573335168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573826688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575399552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a137581691008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137606856832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a138110173312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720786048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a146163236992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a171933040768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a687329116288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r35 : RobS (insert first (PHP 5 4)) 1 (↑a137573302400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137573302400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573302400 a137573302402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302402) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0312 RUPResearch.KernelBase.u2149581322 a137573302402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573302400 a137573302402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302402) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0312 RUPResearch.KernelBase.u2149581322 a137573302402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302408 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302408) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1302 RUPResearch.KernelBase.u2149581322 a137573302408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302432) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_2301 RUPResearch.KernelBase.u2149581322 a137573302432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a137573302912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302912) ((2,3),true) ((3,2),true) (good_php_transport p5_12340 p4_0123 RUPResearch.KernelBase.u550293209602 a137573302912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573304448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573304448) ((2,3),true) ((3,2),true) (good_php_transport p5_13240 p4_1023 RUPResearch.KernelBase.u550293209602 a137573304448 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573310592 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573310592) ((2,3),true) ((3,2),true) (good_php_transport p5_14230 p4_2013 RUPResearch.KernelBase.u550293209602 a137573310592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573335168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335168) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u550293209602 a137573335168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a137573826688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573826688) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u2149581322 a137573826688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137575399552 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137575399552) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u2149581322 a137575399552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137581691008 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581691008) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_3012 RUPResearch.KernelBase.u2149581322 a137581691008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137606856832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606856832) ((2,3),true) ((3,2),true) (good_php_transport p5_32401 p4_0123 RUPResearch.KernelBase.u2149581322 a137606856832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a138110173312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110173312) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2103 RUPResearch.KernelBase.u2149581322 a138110173312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a139720786048 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720786048) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_3102 RUPResearch.KernelBase.u2149581322 a139720786048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a146163236992 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163236992) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_0213 RUPResearch.KernelBase.u2149581322 a146163236992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a171933040768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933040768) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_1203 RUPResearch.KernelBase.u2149581322 a171933040768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a687329116288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687329116288) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_3201 RUPResearch.KernelBase.u2149581322 a687329116288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a8732540960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732540962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732540968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732541088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732541472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732543008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732549152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732573728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((3,1),false),((4,0),false)}

def a8732672032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,1),false),((4,0),false)}

def a8733065248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,1),false),((4,0),false)}

def a8734638112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a8766095392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a9269411872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a10880024608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a43092279328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a146171494432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a558488354848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,1),false),((4,0),false),((4,3),false)}

theorem r36 : RobS (insert first (PHP 5 4)) 1 (↑a8732540960 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8732540960 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8732540960 a8732540962 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732540962) ((3,2),true) ((3,3),true) (good_php_transport p5_04321 p4_0213 RUPResearch.KernelBase.u2149581322 a8732540962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8732540960 a8732540962 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732540962) ((3,2),true) ((3,3),true) (good_php_transport p5_04321 p4_0213 RUPResearch.KernelBase.u2149581322 a8732540962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540968 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732540968) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_1203 RUPResearch.KernelBase.u2149581322 a8732540968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540960 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540960 a8732541088 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732541088) ((3,2),true) ((3,3),true) (good_php_transport p5_02431 p4_3201 RUPResearch.KernelBase.u2149581322 a8732541088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732541472 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732541472) ((3,2),true) ((3,3),true) (good_php_transport p5_14302 p4_0123 RUPResearch.KernelBase.u550293209602 a8732541472 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732543008 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732543008) ((3,2),true) ((3,3),true) (good_php_transport p5_13402 p4_1023 RUPResearch.KernelBase.u550293209602 a8732543008 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732549152 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732549152) ((3,2),true) ((3,3),true) (good_php_transport p5_01432 p4_2013 RUPResearch.KernelBase.u550293209602 a8732549152 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732573728 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732573728) ((3,2),true) ((3,3),true) (good_php_transport p5_12430 p4_3012 RUPResearch.KernelBase.u550293209602 a8732573728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732672032 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732672032) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_0312 RUPResearch.KernelBase.u2149581322 a8732672032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8733065248 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8733065248) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u2149581322 a8733065248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8734638112 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8734638112) ((3,2),true) ((3,3),true) (good_php_transport p5_20431 p4_2301 RUPResearch.KernelBase.u2149581322 a8734638112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540960 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540960 a8766095392 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8766095392) ((3,2),true) ((3,3),true) (good_php_transport p5_34021 p4_0123 RUPResearch.KernelBase.u2149581322 a8766095392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540960 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540960 a9269411872 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9269411872) ((3,3),true) ((4,1),true) (good_php_transport p5_30421 p4_2103 RUPResearch.KernelBase.u2149581322 a9269411872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a10880024608 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10880024608) ((3,2),true) ((4,1),true) (good_php_transport p5_32401 p4_3102 RUPResearch.KernelBase.u2149581322 a10880024608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540960 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540960 a43092279328 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43092279328) ((3,2),true) ((3,3),true) (good_php_transport p5_43021 p4_1023 RUPResearch.KernelBase.u2149581322 a43092279328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a146171494432 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146171494432) ((3,2),true) ((3,3),true) (good_php_transport p5_40321 p4_2013 RUPResearch.KernelBase.u2149581322 a146171494432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a558488354848 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558488354848) ((3,2),true) ((3,3),true) (good_php_transport p5_42301 p4_3012 RUPResearch.KernelBase.u2149581322 a558488354848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34401681440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401681442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401681448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401681568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401681952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401683488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401689632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401714208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,3),false),((3,0),false),((4,1),false)}

def a34401812512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,0),false),((4,1),false)}

def a34402205728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,0),false),((4,1),false)}

def a34403778592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a34535899168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false)}

def a34938552352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,2),false),((4,1),false)}

def a36549165088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a42991616032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a171840634912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a584157495328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,3),false),((3,0),false),((4,1),false),((4,3),false)}

theorem r37 : RobS (insert first (PHP 5 4)) 1 (↑a34401681440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34401681440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34401681440 a34401681442 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401681442) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_0213 RUPResearch.KernelBase.u2149581322 a34401681442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34401681440 a34401681442 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401681442) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_0213 RUPResearch.KernelBase.u2149581322 a34401681442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401681448 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401681448) ((3,2),true) ((3,3),true) (good_php_transport p5_04321 p4_1203 RUPResearch.KernelBase.u2149581322 a34401681448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401681440 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34401681440 a34401681568 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401681568) ((3,2),true) ((3,3),true) (good_php_transport p5_02341 p4_3201 RUPResearch.KernelBase.u2149581322 a34401681568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401681952 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401681952) ((3,2),true) ((3,3),true) (good_php_transport p5_13402 p4_0123 RUPResearch.KernelBase.u550293209602 a34401681952 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401683488 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401683488) ((3,2),true) ((3,3),true) (good_php_transport p5_14302 p4_1023 RUPResearch.KernelBase.u550293209602 a34401683488 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401689632 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401689632) ((3,2),true) ((3,3),true) (good_php_transport p5_01342 p4_2013 RUPResearch.KernelBase.u550293209602 a34401689632 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401714208 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401714208) ((3,2),true) ((3,3),true) (good_php_transport p5_12340 p4_3012 RUPResearch.KernelBase.u550293209602 a34401714208 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401812512 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34401812512) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u2149581322 a34401812512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34402205728 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34402205728) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_1302 RUPResearch.KernelBase.u2149581322 a34402205728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34403778592 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34403778592) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_2301 RUPResearch.KernelBase.u2149581322 a34403778592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401681440 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34401681440 a34401681440 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34401681440 a34535899168 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34535899168) ((3,2),true) ((3,3),true) (good_php_transport p5_34021 p4_1023 RUPResearch.KernelBase.u2149581322 a34535899168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34938552352 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34938552352) ((3,3),true) ((4,2),true) (good_php_transport p5_30421 p4_2013 RUPResearch.KernelBase.u2149581322 a34938552352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a36549165088 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36549165088) ((3,2),true) ((4,2),true) (good_php_transport p5_32401 p4_3012 RUPResearch.KernelBase.u2149581322 a36549165088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a42991616032 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42991616032) ((3,2),true) ((3,3),true) (good_php_transport p5_43021 p4_0123 RUPResearch.KernelBase.u2149581322 a42991616032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a34401681440 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34401681440 a171840634912 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171840634912) ((3,2),true) ((3,3),true) (good_php_transport p5_40321 p4_2103 RUPResearch.KernelBase.u2149581322 a171840634912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34401681440 a584157495328 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584157495328) ((3,2),true) ((3,3),true) (good_php_transport p5_42301 p4_3102 RUPResearch.KernelBase.u2149581322 a584157495328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a9135194120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135194632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135196168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135202312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135226888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135325192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,2),false),((4,0),false)}

def a9135718408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9137291272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,2),false),((4,0),false)}

def a9168748552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9269411848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a11282677768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false)}

def a43494932488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false),((4,1),false)}

def a146574147592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a558891008008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r38 : RobS (insert first (PHP 5 4)) 1 (↑a9135194120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9135194120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9135194120 a9135194122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194122) ((3,3),true) ((4,1),true) (good_php_transport p5_04321 p4_0123 RUPResearch.KernelBase.u2149581322 a9135194122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9135194120 a9135194122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194122) ((3,3),true) ((4,1),true) (good_php_transport p5_04321 p4_0123 RUPResearch.KernelBase.u2149581322 a9135194122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194120 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194120 a9135194152 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194152) ((3,3),true) ((4,1),true) (good_php_transport p5_03421 p4_2103 RUPResearch.KernelBase.u2149581322 a9135194152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194248) ((3,3),true) ((4,1),true) (good_php_transport p5_02431 p4_3102 RUPResearch.KernelBase.u2149581322 a9135194248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194632) ((3,3),true) ((4,1),true) (good_php_transport p5_14032 p4_0123 RUPResearch.KernelBase.u550293209602 a9135194632 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135196168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135196168) ((3,3),true) ((4,1),true) (good_php_transport p5_01432 p4_1023 RUPResearch.KernelBase.u550293209602 a9135196168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135202312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135202312) ((3,3),true) ((4,1),true) (good_php_transport p5_13402 p4_2013 RUPResearch.KernelBase.u550293209602 a9135202312 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135226888 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135226888) ((3,3),true) ((4,1),true) (good_php_transport p5_12403 p4_3012 RUPResearch.KernelBase.u550293209602 a9135226888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135325192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135325192) ((3,3),true) ((4,1),true) (good_php_transport p5_24031 p4_0312 RUPResearch.KernelBase.u2149581322 a9135325192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135718408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135718408) ((3,3),true) ((4,1),true) (good_php_transport p5_20431 p4_1302 RUPResearch.KernelBase.u2149581322 a9135718408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9137291272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9137291272) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_2301 RUPResearch.KernelBase.u2149581322 a9137291272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194120 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194120 a9168748552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9168748552) ((3,3),true) ((4,1),true) (good_php_transport p5_34021 p4_0213 RUPResearch.KernelBase.u2149581322 a9168748552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9269411848 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9269411848) ((3,3),true) ((4,1),true) (good_php_transport p5_30421 p4_1203 RUPResearch.KernelBase.u2149581322 a9269411848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194120 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194120 a11282677768 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11282677768) ((4,1),true) ((4,2),true) (good_php_transport p5_32401 p4_3201 RUPResearch.KernelBase.u2149581322 a11282677768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194120 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194120 a43494932488 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43494932488) ((3,3),true) ((4,2),true) (good_php_transport p5_40321 p4_1023 RUPResearch.KernelBase.u2149581322 a43494932488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a146574147592 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146574147592) ((3,3),true) ((4,1),true) (good_php_transport p5_43021 p4_2013 RUPResearch.KernelBase.u2149581322 a146574147592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a558891008008 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558891008008) ((3,3),true) ((4,1),true) (good_php_transport p5_42031 p4_3012 RUPResearch.KernelBase.u2149581322 a558891008008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34904997890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904997898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904997922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904998018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904998402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((3,2),false),((4,1),false)}

def a34904999938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a34905006082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,2),false),((4,1),false)}

def a34905030658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,2),false),((4,1),false)}

def a34905128962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,2),false),((4,1),false)}

def a34905522178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,2),false),((4,1),false)}

def a34907095042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,2),false),((4,1),false)}

def a34938552322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,2),false),((4,1),false)}

def a35039215618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a37052481538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a43494932482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,0),false),((4,1),false)}

def a172343951362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a584660811778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,1),false),((4,3),false)}

theorem r39 : RobS (insert first (PHP 5 4)) 1 (↑a34904997890 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34904997890 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34904997890 a34904997898 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904997898) ((3,3),true) ((4,2),true) (good_php_transport p5_04321 p4_1023 RUPResearch.KernelBase.u2149581322 a34904997898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34904997890 a34904997890 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34904997890 a34904997898 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904997898) ((3,3),true) ((4,2),true) (good_php_transport p5_04321 p4_1023 RUPResearch.KernelBase.u2149581322 a34904997898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34904997922 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904997922) ((3,3),true) ((4,2),true) (good_php_transport p5_03421 p4_2013 RUPResearch.KernelBase.u2149581322 a34904997922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34904998018 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904998018) ((3,3),true) ((4,2),true) (good_php_transport p5_02431 p4_3012 RUPResearch.KernelBase.u2149581322 a34904998018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34904998402 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904998402) ((3,3),true) ((4,2),true) (good_php_transport p5_01432 p4_0123 RUPResearch.KernelBase.u550293209602 a34904998402 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34904999938 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34904999938) ((3,3),true) ((4,2),true) (good_php_transport p5_14032 p4_1023 RUPResearch.KernelBase.u550293209602 a34904999938 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34905006082 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34905006082) ((3,3),true) ((4,2),true) (good_php_transport p5_13042 p4_2013 RUPResearch.KernelBase.u550293209602 a34905006082 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34905030658 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34905030658) ((3,3),true) ((4,2),true) (good_php_transport p5_12043 p4_3012 RUPResearch.KernelBase.u550293209602 a34905030658 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34905128962 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34905128962) ((3,3),true) ((4,2),true) (good_php_transport p5_20431 p4_0312 RUPResearch.KernelBase.u2149581322 a34905128962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34905522178 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34905522178) ((3,3),true) ((4,2),true) (good_php_transport p5_24031 p4_1302 RUPResearch.KernelBase.u2149581322 a34905522178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34907095042 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34907095042) ((3,3),true) ((4,2),true) (good_php_transport p5_23041 p4_2301 RUPResearch.KernelBase.u2149581322 a34907095042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34904997890 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34904997890 a34938552322 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34938552322) ((3,3),true) ((4,2),true) (good_php_transport p5_30421 p4_0213 RUPResearch.KernelBase.u2149581322 a34938552322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a35039215618 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35039215618) ((3,3),true) ((4,2),true) (good_php_transport p5_34021 p4_1203 RUPResearch.KernelBase.u2149581322 a35039215618 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34904997890 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34904997890 a37052481538 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37052481538) ((4,2),true) ((4,3),true) (good_php_transport p5_32041 p4_3201 RUPResearch.KernelBase.u2149581322 a37052481538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a43494932482 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43494932482) ((3,3),true) ((4,2),true) (good_php_transport p5_40321 p4_0123 RUPResearch.KernelBase.u2149581322 a43494932482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a34904997890 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34904997890 a172343951362 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172343951362) ((3,3),true) ((4,3),true) (good_php_transport p5_43021 p4_2103 RUPResearch.KernelBase.u2149581322 a172343951362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34904997890 a584660811778 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584660811778) ((3,3),true) ((4,2),true) (good_php_transport p5_42031 p4_3102 RUPResearch.KernelBase.u2149581322 a584660811778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137480896520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480896648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480897032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480898568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480904712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137480929288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,3),false),((3,0),false),((4,2),false)}

def a137481027592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,0),false),((4,2),false)}

def a137481420808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137482993672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,0),false),((4,2),false)}

def a137615114248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138017767432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a139628380168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((3,3),false),((4,2),false)}

def a146070831112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a171840634888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a687236710408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r40 : RobS (insert first (PHP 5 4)) 1 (↑a137480896520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137480896520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137480896520 a137480896522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896522) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_0123 RUPResearch.KernelBase.u2149581322 a137480896522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137480896520 a137480896522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896522) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_0123 RUPResearch.KernelBase.u2149581322 a137480896522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137480896552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896552) ((3,2),true) ((3,3),true) (good_php_transport p5_04321 p4_2103 RUPResearch.KernelBase.u2149581322 a137480896552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896648) ((3,2),true) ((3,3),true) (good_php_transport p5_02341 p4_3102 RUPResearch.KernelBase.u2149581322 a137480896648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480897032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480897032) ((3,2),true) ((3,3),true) (good_php_transport p5_13042 p4_0123 RUPResearch.KernelBase.u550293209602 a137480897032 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480898568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480898568) ((3,2),true) ((3,3),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u550293209602 a137480898568 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480904712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480904712) ((3,2),true) ((3,3),true) (good_php_transport p5_14302 p4_2013 RUPResearch.KernelBase.u550293209602 a137480904712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480929288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480929288) ((3,2),true) ((3,3),true) (good_php_transport p5_12304 p4_3012 RUPResearch.KernelBase.u550293209602 a137480929288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137481027592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481027592) ((3,2),true) ((3,3),true) (good_php_transport p5_23041 p4_0312 RUPResearch.KernelBase.u2149581322 a137481027592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137481420808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481420808) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_1302 RUPResearch.KernelBase.u2149581322 a137481420808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137482993672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137482993672) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u2149581322 a137482993672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137615114248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137615114248) ((3,2),true) ((3,3),true) (good_php_transport p5_30421 p4_1023 RUPResearch.KernelBase.u2149581322 a137615114248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a138017767432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138017767432) ((3,3),true) ((4,1),true) (good_php_transport p5_34021 p4_2013 RUPResearch.KernelBase.u2149581322 a138017767432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a139628380168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139628380168) ((3,2),true) ((4,1),true) (good_php_transport p5_32041 p4_3012 RUPResearch.KernelBase.u2149581322 a139628380168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a146070831112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146070831112) ((3,2),true) ((3,3),true) (good_php_transport p5_43021 p4_0213 RUPResearch.KernelBase.u2149581322 a146070831112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a171840634888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171840634888) ((3,2),true) ((3,3),true) (good_php_transport p5_40321 p4_1203 RUPResearch.KernelBase.u2149581322 a171840634888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a687236710408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687236710408) ((3,2),true) ((3,3),true) (good_php_transport p5_42301 p4_3201 RUPResearch.KernelBase.u2149581322 a687236710408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137581559810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581559938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581560322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581561858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581568002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581592578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,3),false),((3,1),false),((4,2),false)}

def a137581690882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137582084098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,1),false),((4,2),false)}

def a137583656962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,1),false),((4,2),false)}

def a137615114242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138118430722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a139729043458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a146171494402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a171941298178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a687337373698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r41 : RobS (insert first (PHP 5 4)) 1 (↑a137581559810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137581559810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137581559810 a137581559818 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559818) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_1023 RUPResearch.KernelBase.u2149581322 a137581559818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a137581559818 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559818) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_1023 RUPResearch.KernelBase.u2149581322 a137581559818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559842 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559842) ((3,2),true) ((3,3),true) (good_php_transport p5_04321 p4_2013 RUPResearch.KernelBase.u2149581322 a137581559842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559938 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559938) ((3,2),true) ((3,3),true) (good_php_transport p5_02341 p4_3012 RUPResearch.KernelBase.u2149581322 a137581559938 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581560322 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581560322) ((3,2),true) ((3,3),true) (good_php_transport p5_01342 p4_0123 RUPResearch.KernelBase.u550293209602 a137581560322 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581561858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581561858) ((3,2),true) ((3,3),true) (good_php_transport p5_13042 p4_1023 RUPResearch.KernelBase.u550293209602 a137581561858 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581568002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581568002) ((3,2),true) ((3,3),true) (good_php_transport p5_14032 p4_2013 RUPResearch.KernelBase.u550293209602 a137581568002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581592578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581592578) ((3,2),true) ((3,3),true) (good_php_transport p5_12034 p4_3012 RUPResearch.KernelBase.u550293209602 a137581592578 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581690882 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581690882) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_0312 RUPResearch.KernelBase.u2149581322 a137581690882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137582084098 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137582084098) ((3,2),true) ((3,3),true) (good_php_transport p5_23041 p4_1302 RUPResearch.KernelBase.u2149581322 a137582084098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137583656962 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137583656962) ((3,2),true) ((3,3),true) (good_php_transport p5_24031 p4_2301 RUPResearch.KernelBase.u2149581322 a137583656962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((2,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a137615114242 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137615114242) ((3,2),true) ((3,3),true) (good_php_transport p5_30421 p4_0123 RUPResearch.KernelBase.u2149581322 a137615114242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a138118430722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138118430722) ((3,3),true) ((4,1),true) (good_php_transport p5_34021 p4_2103 RUPResearch.KernelBase.u2149581322 a138118430722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a139729043458 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139729043458) ((3,2),true) ((4,1),true) (good_php_transport p5_32041 p4_3102 RUPResearch.KernelBase.u2149581322 a139729043458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a146171494402 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146171494402) ((3,2),true) ((3,3),true) (good_php_transport p5_40321 p4_0213 RUPResearch.KernelBase.u2149581322 a146171494402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a171941298178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171941298178) ((3,2),true) ((3,3),true) (good_php_transport p5_43021 p4_1203 RUPResearch.KernelBase.u2149581322 a171941298178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a687337373698 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687337373698) ((3,2),true) ((3,3),true) (good_php_transport p5_42031 p4_3201 RUPResearch.KernelBase.u2149581322 a687337373698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a10737942560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737942688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737943072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737944608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737950752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((3,3),false),((4,0),false)}

def a10737975328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,3),false),((4,0),false)}

def a10738073632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a10740039712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10746331168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,3),false),((4,0),false)}

def a10771496992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10872160288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((3,3),false),((4,0),false)}

def a11274813472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a45097680928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,0),false),((4,1),false)}

def a148176896032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a560493756448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r42 : RobS (insert first (PHP 5 4)) 1 (↑a10737942560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10737942560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737942560 a10737942562 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737942562) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_0213 RUPResearch.KernelBase.u2149581322 a10737942562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737942560 a10737942562 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737942562) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_0213 RUPResearch.KernelBase.u2149581322 a10737942562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737942568 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737942568) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_1203 RUPResearch.KernelBase.u2149581322 a10737942568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737942560 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942560 a10737942688 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737942688) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_3201 RUPResearch.KernelBase.u2149581322 a10737942688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737943072 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737943072) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_0123 RUPResearch.KernelBase.u550293209602 a10737943072 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737944608 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737944608) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_1023 RUPResearch.KernelBase.u550293209602 a10737944608 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737950752 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737950752) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2013 RUPResearch.KernelBase.u550293209602 a10737950752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737975328 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737975328) ((2,3),true) ((3,2),true) (good_php_transport p5_13420 p4_3012 RUPResearch.KernelBase.u550293209602 a10737975328 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10738073632 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10738073632) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_0123 RUPResearch.KernelBase.u2149581322 a10738073632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737942560 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942560 a10740039712 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10740039712) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_2103 RUPResearch.KernelBase.u2149581322 a10740039712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10746331168 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10746331168) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_3102 RUPResearch.KernelBase.u2149581322 a10746331168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10771496992 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771496992) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0312 RUPResearch.KernelBase.u2149581322 a10771496992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10872160288 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10872160288) ((2,3),true) ((3,2),true) (good_php_transport p5_32401 p4_1302 RUPResearch.KernelBase.u2149581322 a10872160288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a11274813472 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274813472) ((2,3),true) ((4,1),true) (good_php_transport p5_30421 p4_2301 RUPResearch.KernelBase.u2149581322 a11274813472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737942560 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942560 a10737942560 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942560 a45097680928 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097680928) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_1023 RUPResearch.KernelBase.u2149581322 a45097680928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a148176896032 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176896032) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_2013 RUPResearch.KernelBase.u2149581322 a148176896032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a560493756448 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560493756448) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_3012 RUPResearch.KernelBase.u2149581322 a560493756448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a36507353120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507353122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507353128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507353248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507353632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507355168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507361312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507385888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,3),false),((4,1),false)}

def a36507877408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,3),false),((4,1),false)}

def a36509450272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,3),false),((4,1),false)}

def a36515741728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,3),false),((4,1),false)}

def a36540907552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,3),false),((4,1),false)}

def a36641570848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,3),false),((4,1),false)}

def a37044224032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,2),false),((3,3),false),((4,1),false)}

def a45097287712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a173946306592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,1),false),((4,2),false)}

def a586263167008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r43 : RobS (insert first (PHP 5 4)) 1 (↑a36507353120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a36507353120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36507353120 a36507353122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507353122) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_0213 RUPResearch.KernelBase.u2149581322 a36507353122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36507353120 a36507353122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507353122) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_0213 RUPResearch.KernelBase.u2149581322 a36507353122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507353128 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507353128) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_1203 RUPResearch.KernelBase.u2149581322 a36507353128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507353120 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507353120 a36507353248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507353248) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_3201 RUPResearch.KernelBase.u2149581322 a36507353248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507353632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507353632) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_0123 RUPResearch.KernelBase.u550293209602 a36507353632 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507355168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507355168) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_1023 RUPResearch.KernelBase.u550293209602 a36507355168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507361312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507361312) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_2013 RUPResearch.KernelBase.u550293209602 a36507361312 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507385888 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507385888) ((2,3),true) ((3,2),true) (good_php_transport p5_13240 p4_3012 RUPResearch.KernelBase.u550293209602 a36507385888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507353120 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507353120 a36507877408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36507877408) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_1023 RUPResearch.KernelBase.u2149581322 a36507877408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36509450272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509450272) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_2013 RUPResearch.KernelBase.u2149581322 a36509450272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36515741728 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36515741728) ((3,2),true) ((4,2),true) (good_php_transport p5_23401 p4_3012 RUPResearch.KernelBase.u2149581322 a36515741728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36540907552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36540907552) ((2,3),true) ((3,2),true) (good_php_transport p5_32401 p4_0312 RUPResearch.KernelBase.u2149581322 a36540907552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36641570848 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36641570848) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_1302 RUPResearch.KernelBase.u2149581322 a36641570848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a37044224032 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37044224032) ((2,3),true) ((4,2),true) (good_php_transport p5_30241 p4_2301 RUPResearch.KernelBase.u2149581322 a37044224032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507353120 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507353120 a45097287712 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097287712) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_0123 RUPResearch.KernelBase.u2149581322 a45097287712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a36507353120 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36507353120 a173946306592 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946306592) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_2103 RUPResearch.KernelBase.u2149581322 a173946306592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36507353120 a586263167008 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586263167008) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_3102 RUPResearch.KernelBase.u2149581322 a586263167008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a10739515400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739517448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739523592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739548168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739646472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10740039688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10747904008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,3),false),((4,0),false)}

def a10773069832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10873733128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a11276386312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((3,3),false),((4,0),false)}

def a45099253768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148178468872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a560495329288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r44 : RobS (insert first (PHP 5 4)) 1 (↑a10739515400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10739515400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10739515400 a10739515402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515402) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u2149581322 a10739515402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10739515400 a10739515402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515402) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u2149581322 a10739515402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10739515432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515432) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_2103 RUPResearch.KernelBase.u2149581322 a10739515432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515528 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515528) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_3102 RUPResearch.KernelBase.u2149581322 a10739515528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515912) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_0123 RUPResearch.KernelBase.u550293209602 a10739515912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739517448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739517448) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u550293209602 a10739517448 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739523592 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739523592) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_2013 RUPResearch.KernelBase.u550293209602 a10739523592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739548168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739548168) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_3012 RUPResearch.KernelBase.u550293209602 a10739548168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739646472 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739646472) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_0213 RUPResearch.KernelBase.u2149581322 a10739646472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10740039688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10740039688) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_1203 RUPResearch.KernelBase.u2149581322 a10740039688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10747904008 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10747904008) ((3,2),true) ((4,1),true) (good_php_transport p5_23401 p4_3201 RUPResearch.KernelBase.u2149581322 a10747904008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10773069832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10773069832) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_0312 RUPResearch.KernelBase.u2149581322 a10773069832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10873733128 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10873733128) ((2,3),true) ((3,2),true) (good_php_transport p5_30421 p4_1302 RUPResearch.KernelBase.u2149581322 a10873733128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a11276386312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11276386312) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_2301 RUPResearch.KernelBase.u2149581322 a11276386312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a45099253768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45099253768) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_1023 RUPResearch.KernelBase.u2149581322 a45099253768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a148178468872 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148178468872) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_2013 RUPResearch.KernelBase.u2149581322 a148178468872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a560495329288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560495329288) ((2,3),true) ((3,2),true) (good_php_transport p5_43021 p4_3012 RUPResearch.KernelBase.u2149581322 a560495329288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a36509319170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509319178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509319202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509319298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509319682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509321218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509327362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509351938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509450242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,3),false),((4,1),false)}

def a36509843458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,3),false),((4,1),false)}

def a36517707778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,3),false),((4,1),false)}

def a36542873602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false)}

def a36643536898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,3),false),((4,1),false)}

def a37046190082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,2),false),((3,3),false),((4,1),false)}

def a45099253762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a173948272642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a586265133058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r45 : RobS (insert first (PHP 5 4)) 1 (↑a36509319170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a36509319170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36509319170 a36509319178 (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509319178) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_1023 RUPResearch.KernelBase.u2149581322 a36509319178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36509319170 a36509319170 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36509319170 a36509319178 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509319178) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_1023 RUPResearch.KernelBase.u2149581322 a36509319178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509319202 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509319202) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_2013 RUPResearch.KernelBase.u2149581322 a36509319202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509319298 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509319298) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_3012 RUPResearch.KernelBase.u2149581322 a36509319298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509319682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509319682) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u550293209602 a36509319682 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509321218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509321218) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_1023 RUPResearch.KernelBase.u550293209602 a36509321218 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509327362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509327362) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_2013 RUPResearch.KernelBase.u550293209602 a36509327362 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509351938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509351938) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_3012 RUPResearch.KernelBase.u550293209602 a36509351938 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509450242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509450242) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_0213 RUPResearch.KernelBase.u2149581322 a36509450242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509843458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36509843458) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_1203 RUPResearch.KernelBase.u2149581322 a36509843458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509319170 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36509319170 a36517707778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36517707778) ((3,2),true) ((4,2),true) (good_php_transport p5_23041 p4_3201 RUPResearch.KernelBase.u2149581322 a36517707778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36542873602 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36542873602) ((2,3),true) ((3,2),true) (good_php_transport p5_30421 p4_0312 RUPResearch.KernelBase.u2149581322 a36542873602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36643536898 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36643536898) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_1302 RUPResearch.KernelBase.u2149581322 a36643536898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a37046190082 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37046190082) ((2,3),true) ((4,2),true) (good_php_transport p5_32041 p4_2301 RUPResearch.KernelBase.u2149581322 a37046190082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509319170 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36509319170 a45099253762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45099253762) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_0123 RUPResearch.KernelBase.u2149581322 a45099253762 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a36509319170 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36509319170 a173948272642 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173948272642) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_2103 RUPResearch.KernelBase.u2149581322 a173948272642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a36509319170 a586265133058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586265133058) ((2,3),true) ((3,2),true) (good_php_transport p5_43021 p4_3102 RUPResearch.KernelBase.u2149581322 a586265133058 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549789892640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789893152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789894688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789900832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789925408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,0),false),((4,3),false)}

def a549790023712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549791989792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549798281248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((3,0),false),((4,3),false)}

def a549924110368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,1),false),((4,3),false)}

def a550326763552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a551937376288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a558379827232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a584149631008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,1),false),((4,3),false)}

def a687228846112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r46 : RobS (insert first (PHP 5 4)) 1 (↑a549789892640 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549789892640 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789892640 a549789892642 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789892642) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0213 RUPResearch.KernelBase.u2149581322 a549789892642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789892640 a549789892642 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789892642) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0213 RUPResearch.KernelBase.u2149581322 a549789892642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892648 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789892648) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_1203 RUPResearch.KernelBase.u2149581322 a549789892648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892640 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892640 a549789892768 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789892768) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_3201 RUPResearch.KernelBase.u2149581322 a549789892768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789893152 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789893152) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_0123 RUPResearch.KernelBase.u550293209602 a549789893152 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789894688 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789894688) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_1023 RUPResearch.KernelBase.u550293209602 a549789894688 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789900832 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900832) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2013 RUPResearch.KernelBase.u550293209602 a549789900832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789925408 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789925408) ((2,3),true) ((3,2),true) (good_php_transport p5_14320 p4_3012 RUPResearch.KernelBase.u550293209602 a549789925408 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549790023712 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549790023712) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_0123 RUPResearch.KernelBase.u2149581322 a549790023712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892640 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892640 a549791989792 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791989792) ((2,3),true) ((3,2),true) (good_php_transport p5_20341 p4_2103 RUPResearch.KernelBase.u2149581322 a549791989792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549798281248 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549798281248) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3102 RUPResearch.KernelBase.u2149581322 a549798281248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892640 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892640 a549924110368 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549924110368) ((2,3),true) ((3,2),true) (good_php_transport p5_32041 p4_1023 RUPResearch.KernelBase.u2149581322 a549924110368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a550326763552 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326763552) ((2,3),true) ((3,3),true) (good_php_transport p5_30241 p4_2013 RUPResearch.KernelBase.u2149581322 a550326763552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a551937376288 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551937376288) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u2149581322 a551937376288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a558379827232 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379827232) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_0312 RUPResearch.KernelBase.u2149581322 a558379827232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a584149631008 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149631008) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_1302 RUPResearch.KernelBase.u2149581322 a584149631008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a687228846112 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228846112) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_2301 RUPResearch.KernelBase.u2149581322 a687228846112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892640 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a549791465480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791467528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791473672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791498248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791596552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791989768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549799854088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a549925683208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550328336392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a551938949128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a558381400072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a584151203848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,1),false),((4,3),false)}

def a687230418952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r47 : RobS (insert first (PHP 5 4)) 1 (↑a549791465480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549791465480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549791465480 a549791465482 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465482) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u2149581322 a549791465482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549791465480 a549791465482 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465482) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u2149581322 a549791465482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549791465512 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465512) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_2103 RUPResearch.KernelBase.u2149581322 a549791465512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465608 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465608) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_3102 RUPResearch.KernelBase.u2149581322 a549791465608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465992) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_0123 RUPResearch.KernelBase.u550293209602 a549791465992 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791467528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791467528) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u550293209602 a549791467528 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791473672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791473672) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_2013 RUPResearch.KernelBase.u550293209602 a549791473672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791498248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791498248) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_3012 RUPResearch.KernelBase.u550293209602 a549791498248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791596552 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791596552) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_0213 RUPResearch.KernelBase.u2149581322 a549791596552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791989768 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791989768) ((2,3),true) ((3,2),true) (good_php_transport p5_20341 p4_1203 RUPResearch.KernelBase.u2149581322 a549791989768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549799854088 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549799854088) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3201 RUPResearch.KernelBase.u2149581322 a549799854088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549925683208 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549925683208) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_1023 RUPResearch.KernelBase.u2149581322 a549925683208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a550328336392 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550328336392) ((2,3),true) ((3,3),true) (good_php_transport p5_32041 p4_2013 RUPResearch.KernelBase.u2149581322 a550328336392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a551938949128 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551938949128) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_3012 RUPResearch.KernelBase.u2149581322 a551938949128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a558381400072 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558381400072) ((2,3),true) ((3,2),true) (good_php_transport p5_43021 p4_0312 RUPResearch.KernelBase.u2149581322 a558381400072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a584151203848 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584151203848) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_1302 RUPResearch.KernelBase.u2149581322 a584151203848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a687230418952 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687230418952) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_2301 RUPResearch.KernelBase.u2149581322 a687230418952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

#print axioms r47

end RUPResearch.KernelDominance6
