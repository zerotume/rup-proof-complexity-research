import KernelBaseNode2

namespace RUPResearch.KernelBase

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r12 : RobS (PHP 5 4) 1 (↑u131594 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u131594) good131594) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u131594 u131594 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u131594) good131594))
  · exact Or.inl (branch_weaken u131594 u131594 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u131594) good131594))
  · exact Or.inl (branch_weaken u131594 u551911850602 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551911850602) good551911850602))
  · exact Or.inl (branch_weaken u131594 u137978061466 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u551911850602 u137978061466 (by decide +kernel) (good_php (U := u551911850602) good551911850602)))
  · exact Or.inl (branch_weaken u131594 u131594 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u131594) good131594))
  · exact Or.inl (branch_weaken u131594 u133642 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u133642) good133642))
  · exact Or.inl (branch_weaken u131594 u139786 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u139786) good139786))
  · exact Or.inl (branch_weaken u131594 u164362 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u139786 u164362 (by decide +kernel) (good_php (U := u139786) good139786)))
  · exact Or.inl (branch_weaken u131594 u131594 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u131594) good131594))
  · exact Or.inl (branch_weaken u131594 u655882 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u133642 u655882 (by decide +kernel) (good_php (U := u133642) good133642)))
  · exact Or.inl (branch_weaken u131594 u2228746 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u139786 u2228746 (by decide +kernel) (good_php (U := u139786) good139786)))
  · exact Or.inl (branch_weaken u131594 u8520202 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p11 p14 u139786 u8520202 (by decide +kernel) (good_php (U := u139786) good139786)))
  · exact Or.inl (branch_weaken u131594 u33686026 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u33686026) good33686026))
  · exact Or.inl (branch_weaken u131594 u134349322 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u134349322) good134349322))
  · exact Or.inl (branch_weaken u131594 u537002506 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u537002506) good537002506))
  · exact Or.inl (branch_weaken u131594 u2147615242 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u537002506 u2147615242 (by decide +kernel) (good_php (U := u537002506) good537002506)))
  · exact Or.inl (branch_weaken u131594 u8590066186 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u33686026 u8590066186 (by decide +kernel) (good_php (U := u33686026) good33686026)))
  · exact Or.inl (branch_weaken u131594 u34359869962 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u134349322 u34359869962 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u131594 u137439085066 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u537002506 u137439085066 (by decide +kernel) (good_php (U := u537002506) good537002506)))
  · exact Or.inl (branch_weaken u131594 u549755945482 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p28 p14 u537002506 u549755945482 (by decide +kernel) (good_php (U := u537002506) good537002506)))

theorem r13 : RobS (PHP 5 4) 1 (↑u2105354 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u2105354) good2105354) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2105354 u2105354 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2105354) good2105354))
  · exact Or.inl (branch_weaken u2105354 u2105354 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2105354) good2105354))
  · exact Or.inl (branch_weaken u2105354 u551913824362 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p2 u551911850602 u551913824362 (by decide +kernel) (good_php (U := u551911850602) good551911850602)))
  · exact Or.inl (branch_weaken u2105354 u137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u551911719018 u137977929882 (by decide +kernel) (good_php (U := u551911719018) good551911719018)))
  · exact Or.inl (branch_weaken u2105354 u2105866 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p9 u533002 u2105866 (by decide +kernel) (good_php (U := u533002) good533002)))
  · exact Or.inl (branch_weaken u2105354 u2107402 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p4 p17 u533002 u2107402 (by decide +kernel) (good_php (U := u533002) good533002)))
  · exact Or.inl (branch_weaken u2105354 u2105354 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2105354) good2105354))
  · exact Or.inl (branch_weaken u2105354 u2138122 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p26 u172042 u2138122 (by decide +kernel) (good_php (U := u172042) good172042)))
  · exact Or.inl (branch_weaken u2105354 u2236426 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p9 u533002 u2236426 (by decide +kernel) (good_php (U := u533002) good533002)))
  · exact Or.inl (branch_weaken u2105354 u2629642 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p6 p17 u533002 u2629642 (by decide +kernel) (good_php (U := u533002) good533002)))
  · exact Or.inl (branch_weaken u2105354 u2105354 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2105354) good2105354))
  · exact Or.inl (branch_weaken u2105354 u10493962 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p26 u172042 u10493962 (by decide +kernel) (good_php (U := u172042) good172042)))
  · exact Or.inl (branch_weaken u2105354 u35659786 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u35659786) good35659786))
  · exact Or.inl (branch_weaken u2105354 u136323082 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u35659786 u136323082 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u2105354 u538976266 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u538976266) good538976266))
  · exact Or.inl (branch_weaken u2105354 u2149589002 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2149589002) good2149589002))
  · exact Or.inl (branch_weaken u2105354 u8592039946 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u35659786 u8592039946 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u2105354 u34361843722 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p28 p1 u35659786 u34361843722 (by decide +kernel) (good_php (U := u35659786) good35659786)))
  · exact Or.inl (branch_weaken u2105354 u137441058826 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u538976266 u137441058826 (by decide +kernel) (good_php (U := u538976266) good538976266)))
  · exact Or.inl (branch_weaken u2105354 u549757919242 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u2149589002 u549757919242 (by decide +kernel) (good_php (U := u2149589002) good2149589002)))

theorem r14 : RobS (PHP 5 4) 1 (↑u524810 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u524810) good524810) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u524810 u524810 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u524810) good524810))
  · exact Or.inl (branch_weaken u524810 u524810 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u524810) good524810))
  · exact Or.inl (branch_weaken u524810 u551912243818 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u551912243818) good551912243818))
  · exact Or.inl (branch_weaken u524810 u137978454682 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u551912243818 u137978454682 (by decide +kernel) (good_php (U := u551912243818) good551912243818)))
  · exact Or.inl (branch_weaken u524810 u524810 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u524810) good524810))
  · exact Or.inl (branch_weaken u524810 u526858 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u133642 u526858 (by decide +kernel) (good_php (U := u133642) good133642)))
  · exact Or.inl (branch_weaken u524810 u533002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u533002) good533002))
  · exact Or.inl (branch_weaken u524810 u557578 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u533002 u557578 (by decide +kernel) (good_php (U := u533002) good533002)))
  · exact Or.inl (branch_weaken u524810 u655882 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u133642 u655882 (by decide +kernel) (good_php (U := u133642) good133642)))
  · exact Or.inl (branch_weaken u524810 u524810 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u524810) good524810))
  · exact Or.inl (branch_weaken u524810 u2621962 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p1 u533002 u2621962 (by decide +kernel) (good_php (U := u533002) good533002)))
  · exact Or.inl (branch_weaken u524810 u8913418 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p11 p29 u533002 u8913418 (by decide +kernel) (good_php (U := u533002) good533002)))
  · exact Or.inl (branch_weaken u524810 u34079242 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u134349322 u34079242 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u524810 u134742538 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p30 p1 u134349322 u134742538 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u524810 u537395722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u537395722) good537395722))
  · exact Or.inl (branch_weaken u524810 u2148008458 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u537395722 u2148008458 (by decide +kernel) (good_php (U := u537395722) good537395722)))
  · exact Or.inl (branch_weaken u524810 u8590459402 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u134349322 u8590459402 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u524810 u34360263178 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p31 p1 u134349322 u34360263178 (by decide +kernel) (good_php (U := u134349322) good134349322)))
  · exact Or.inl (branch_weaken u524810 u137439478282 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u537395722 u137439478282 (by decide +kernel) (good_php (U := u537395722) good537395722)))
  · exact Or.inl (branch_weaken u524810 u549756338698 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p28 p14 u537395722 u549756338698 (by decide +kernel) (good_php (U := u537395722) good537395722)))

theorem r15 : RobS (PHP 5 4) 1 (↑u2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars (good_php (U := u2099202) good2099202) ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2099202 u2099202 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2099202) good2099202))
  · exact Or.inl (branch_weaken u2099202 u2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u2097674 u2099210 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u2099202 u2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p2 u2097674 u2099234 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u2099202 u2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u8396810 u2099330 (by decide +kernel) (good_php (U := u8396810) good8396810)))
  · exact Or.inl (branch_weaken u2099202 u2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u2097674 u2099714 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u2099202 u2099202 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2099202) good2099202))
  · exact Or.inl (branch_weaken u2099202 u2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p19 p32 u2097674 u2107394 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u2099202 u2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p18 u8396810 u2131970 (by decide +kernel) (good_php (U := u8396810) good8396810)))
  · exact Or.inl (branch_weaken u2099202 u2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p9 u2097674 u2230274 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u2099202 u2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p33 p17 u2097674 u2623490 (by decide +kernel) (good_php (U := u2097674) good2097674)))
  · exact Or.inl (branch_weaken u2099202 u2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2099202) good2099202))
  · exact Or.inl (branch_weaken u2099202 u10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p26 u8396810 u10487810 (by decide +kernel) (good_php (U := u8396810) good8396810)))
  · exact Or.inl (branch_weaken u2099202 u35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u537395714 u35653634 (by decide +kernel) (good_php (U := u537395714) good537395714)))
  · exact Or.inl (branch_weaken u2099202 u136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p20 p1 u537395714 u136316930 (by decide +kernel) (good_php (U := u537395714) good537395714)))
  · exact Or.inl (branch_weaken u2099202 u538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p34 p2 u537395714 u538970114 (by decide +kernel) (good_php (U := u537395714) good537395714)))
  · exact Or.inl (branch_weaken u2099202 u2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php (U := u2149582850) good2149582850))
  · exact Or.inl (branch_weaken u2099202 u8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u537395714 u8592033794 (by decide +kernel) (good_php (U := u537395714) good537395714)))
  · exact Or.inl (branch_weaken u2099202 u34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p21 p1 u537395714 u34361837570 (by decide +kernel) (good_php (U := u537395714) good537395714)))
  · exact Or.inl (branch_weaken u2099202 u137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p35 p2 u537395714 u137441052674 (by decide +kernel) (good_php (U := u537395714) good537395714)))
  · exact Or.inl (branch_weaken u2099202 u549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u2149582850 u549757913090 (by decide +kernel) (good_php (U := u2149582850) good2149582850)))

end RUPResearch.KernelBase
