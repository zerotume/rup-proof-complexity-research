import KernelBaseNode4

namespace RUPResearch.KernelBase

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r20 : RobS (PHP 5 4) 1 (↑u134742530 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u134742530) good134742530) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u134742530 u134742530 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u134742530) good134742530))
  · exact Or.inl (branch_weaken u134742530 u134742538 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p30 p1 u134349322 u134742538 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u134742530 u134742562 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p30 p9 u35659786 u134742562 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u134742530 u134742658 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p30 p10 u35659786 u134742658 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u134742530 u134742530 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u134742530) good134742530))
  · exact Or.inl (branch_weaken u134742530 u134744578 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p36 p1 u134349322 u134744578 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u134742530 u134750722 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p36 p9 u35659786 u134750722 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u134742530 u134775298 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p36 p10 u35659786 u134775298 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u134742530 u134873602 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p5 u134349322 u134873602 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u134742530 u134742530 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u134742530) good134742530))
  · exact Or.inl (branch_weaken u134742530 u136839682 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p6 p17 u35659786 u136839682 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u134742530 u143131138 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p18 u35659786 u143131138 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u134742530 u168296962 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p7 p5 u134349322 u168296962 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u134742530 u134742530 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u134742530) good134742530))
  · exact Or.inl (branch_weaken u134742530 u671613442 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p7 p17 u35659786 u671613442 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u134742530 u2282226178 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p7 p18 u35659786 u2282226178 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u134742530 u8724677122 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u34494087682 u8724677122 (by decide +kernel) (good_php (U := u34494087682) good34494087682)))
  · exact Or.inl (branch_weaken u134742530 u34494480898 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p37 p1 u34494087682 u34494480898 (by decide +kernel) (good_php (U := u34494087682) good34494087682)))
  · exact Or.inl (branch_weaken u134742530 u137573696002 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u137573696002) good137573696002))
  · exact Or.inl (branch_weaken u134742530 u549890556418 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u137573696002 u549890556418 (by decide +kernel) (good_php (U := u137573696002) good137573696002)))

theorem r21 : RobS (PHP 5 4) 1 (↑u537395714 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u537395714) good537395714) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u537395714 u537395714 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u537395714) good537395714))
  · exact Or.inl (branch_weaken u537395714 u537395722 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u537395722) good537395722))
  · exact Or.inl (branch_weaken u537395714 u537395746 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p15 p9 u537395722 u537395746 (by decide +kernel) (good_php (U := u537395722) good537395722)))
  · exact Or.inl (branch_weaken u537395714 u537395842 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u2149581322 u537395842 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u537395714 u537395714 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u537395714) good537395714))
  · exact Or.inl (branch_weaken u537395714 u537397762 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u537395722 u537397762 (by decide +kernel) (good_php (U := u537395722) good537395722)))
  · exact Or.inl (branch_weaken u537395714 u537403906 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p23 p9 u537395722 u537403906 (by decide +kernel) (good_php (U := u537395722) good537395722)))
  · exact Or.inl (branch_weaken u537395714 u537428482 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p10 u2149581322 u537428482 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u537395714 u537526786 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p5 u537002506 u537526786 (by decide +kernel) (good_php (U := u537002506) good537002506)))
  · exact Or.inl (branch_weaken u537395714 u537395714 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u537395714) good537395714))
  · exact Or.inl (branch_weaken u537395714 u539492866 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p6 p32 u35659786 u539492866 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u537395714 u545784322 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p18 u2149589002 u545784322 (by decide +kernel) (good_php (U := u2149589002) good2149589002)))
  · exact Or.inl (branch_weaken u537395714 u570950146 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p7 p9 u537002506 u570950146 (by decide +kernel) (good_php (U := u537002506) good537002506)))
  · exact Or.inl (branch_weaken u537395714 u671613442 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p7 p17 u35659786 u671613442 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u537395714 u537395714 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u537395714) good537395714))
  · exact Or.inl (branch_weaken u537395714 u2684879362 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p7 p26 u2149589002 u2684879362 (by decide +kernel) (good_php (U := u2149589002) good2149589002)))
  · exact Or.inl (branch_weaken u537395714 u9127330306 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u137573302786 u9127330306 (by decide +kernel) (good_php (U := u137573302786) good137573302786)))
  · exact Or.inl (branch_weaken u537395714 u34897134082 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u137573696002 u34897134082 (by decide +kernel) (good_php (U := u137573696002) good137573696002)))
  · exact Or.inl (branch_weaken u537395714 u137976349186 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p38 p9 u137573696002 u137976349186 (by decide +kernel) (good_php (U := u137573696002) good137573696002)))
  · exact Or.inl (branch_weaken u537395714 u550293209602 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u550293209602) good550293209602))

theorem r22 : RobS (PHP 5 4) 1 (↑u2149582850 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u2149582850) good2149582850) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2149582850 u2149582850 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2149582850) good2149582850))
  · exact Or.inl (branch_weaken u2149582850 u2149582858 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u2149581322 u2149582858 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2149582882 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p2 u2149581322 u2149582882 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2149582978 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p12 p3 u2149581322 u2149582978 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2149583362 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u2149581322 u2149583362 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2149582850 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2149582850) good2149582850))
  · exact Or.inl (branch_weaken u2149582850 u2149591042 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p19 p32 u2149581322 u2149591042 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2149615618 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p20 p39 u2149581322 u2149615618 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2149713922 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p9 u2149581322 u2149713922 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2150107138 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p33 p17 u2149581322 u2150107138 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2149582850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2149582850) good2149582850))
  · exact Or.inl (branch_weaken u2149582850 u2157971458 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p34 p27 u2149581322 u2157971458 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2183137282 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p7 p10 u2149581322 u2183137282 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2283800578 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p40 p18 u2149581322 u2283800578 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2686453762 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p41 p26 u2149581322 u2686453762 (by decide +kernel) (good_php (U := u2149581322) good2149581322)))
  · exact Or.inl (branch_weaken u2149582850 u2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2149582850) good2149582850))
  · exact Or.inl (branch_weaken u2149582850 u10739517442 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u550293209602 u10739517442 (by decide +kernel) (good_php (U := u550293209602) good550293209602)))
  · exact Or.inl (branch_weaken u2149582850 u36509321218 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p21 p1 u550293209602 u36509321218 (by decide +kernel) (good_php (U := u550293209602) good550293209602)))
  · exact Or.inl (branch_weaken u2149582850 u139588536322 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p35 p2 u550293209602 u139588536322 (by decide +kernel) (good_php (U := u550293209602) good550293209602)))
  · exact Or.inl (branch_weaken u2149582850 u551905396738 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p42 p3 u550293209602 u551905396738 (by decide +kernel) (good_php (U := u550293209602) good550293209602)))

theorem r23 : RobS (PHP 5 4) 1 (↑u551911719018 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u551911719018) good551911719018) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719018) good551911719018))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719018) good551911719018))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719018) good551911719018))
  · exact Or.inr (branch_weaken u551911719018 u551911719018 ((0,3),true) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719018) good551911719018))
  · exact Or.inl (branch_weaken u551911719018 u551911719530 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719530) good551911719530))
  · exact Or.inl (branch_weaken u551911719018 u551911721066 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u551911719530 u551911721066 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u551911727210 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p2 u551911719530 u551911727210 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719018) good551911719018))
  · exact Or.inl (branch_weaken u551911719018 u551911850090 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u551911719530 u551911850090 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u551912243306 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p11 p1 u551911719530 u551912243306 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u551913816170 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p2 u551911719530 u551913816170 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719018) good551911719018))
  · exact Or.inl (branch_weaken u551911719018 u551945273450 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u551911719530 u551945273450 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u552045936746 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p12 p1 u551911719530 u552045936746 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u552448589930 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p12 p2 u551911719530 u552448589930 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719018) good551911719018))
  · exact Or.inl (branch_weaken u551911719018 u560501653610 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u551911719530 u560501653610 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u586271457386 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p13 p1 u551911719530 u586271457386 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u689350672490 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p13 p2 u551911719530 u689350672490 (by decide +kernel) (good_php (U := u551911719530) good551911719530)))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911719018) good551911719018))

end RUPResearch.KernelBase
