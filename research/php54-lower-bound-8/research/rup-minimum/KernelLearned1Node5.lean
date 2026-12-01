import KernelLearned1Node4

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r40 : RobS (insert first (PHP 5 4)) 1 (↑a8590460936 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8590460936 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590460936 a8590460938 (by decide +kernel) (good_php_insert_small (C := first) (U := a8590460938) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u134349322 a8590460938 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590460936 a8590460938 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590460938) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u134349322 a8590460938 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8590460936 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590460936 a8590460968 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590460968) (good_php_transport p5_01243 p4_1203 RUPResearch.KernelBase.u537002506 a8590460968 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8590461064 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590461064) (good_php_transport p5_01243 p4_1302 RUPResearch.KernelBase.u537002506 a8590461064 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8590461448 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590461448) (good_php_transport p5_10243 p4_1023 RUPResearch.KernelBase.u134349322 a8590461448 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8590460936 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590460936 a8590469128 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590469128) (good_php_transport p5_10243 p4_1203 RUPResearch.KernelBase.u537002506 a8590469128 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8590493704 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590493704) (good_php_transport p5_10243 p4_1302 RUPResearch.KernelBase.u537002506 a8590493704 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8590592008 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590592008) (good_php_transport p5_20143 p4_1023 RUPResearch.KernelBase.u134349322 a8590592008 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8590460936 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590460936 a8592558088 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8592558088) (good_php_transport p5_20143 p4_1203 RUPResearch.KernelBase.u537002506 a8592558088 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8598849544 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8598849544) (good_php_transport p5_20143 p4_1302 RUPResearch.KernelBase.u537002506 a8598849544 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8624015368 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8624015368) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u34494087682 a8624015368 (by decide +kernel) RUPResearch.KernelBase.good34494087682) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8724678664 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8724678664) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u34393424386 a8724678664 (by decide +kernel) RUPResearch.KernelBase.good34393424386) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a9127331848 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a9127331848) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u137573302786 a9127331848 (by decide +kernel) RUPResearch.KernelBase.good137573302786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a10737944584 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a10737944584) (good_php_transport p5_01243 p4_1032 RUPResearch.KernelBase.u137573302786 a10737944584 (by decide +kernel) RUPResearch.KernelBase.good137573302786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a8590460936 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590460936 a42950199304 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a42950199304) (good_php_transport p5_40123 p4_1023 RUPResearch.KernelBase.u33686026 a42950199304 (by decide +kernel) RUPResearch.KernelBase.good33686026) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a146029414408 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a146029414408) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u538976266 a146029414408 (by decide +kernel) RUPResearch.KernelBase.good538976266) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460936 a558346274824 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a558346274824) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u538976266 a558346274824 (by decide +kernel) RUPResearch.KernelBase.good538976266) (by decide +kernel)))

theorem r41 : RobS (insert first (PHP 5 4)) 1 (↑a34359869954 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34359869954) (by decide +kernel) (transport p5_01243 p4_0123 a134349314 a34359869954 (by decide +kernel) RUPResearch.KernelBase.r19)

theorem r42 : RobS (insert first (PHP 5 4)) 1 (↑a34361837576 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34361837576) (by decide +kernel) (transport p5_01423 p4_1203 a134349314 a34361837576 (by decide +kernel) RUPResearch.KernelBase.r19)

theorem r43 : RobS (insert first (PHP 5 4)) 1 (↑a137441052680 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,2),false)) (by decide +kernel) 1 (↑a137441052680) (by decide +kernel) (transport p5_01243 p4_1203 a134742530 a137441052680 (by decide +kernel) RUPResearch.KernelBase.r20)

theorem r44 : RobS (insert first (PHP 5 4)) 1 (↑a549757913096 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,3),false)) (by decide +kernel) 1 (↑a549757913096) (by decide +kernel) (transport p5_01243 p4_1230 a537395714 a549757913096 (by decide +kernel) RUPResearch.KernelBase.r21)

theorem r45 : RobS (insert first (PHP 5 4)) 1 (↑a34360264706 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a34360264706) (by decide +kernel) (transport p5_12403 p4_1023 a134349314 a34360264706 (by decide +kernel) RUPResearch.KernelBase.r19)

theorem r46 : RobS (insert first (PHP 5 4)) 1 (↑a8590459394 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8590459394 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590459394 a8590459402 (by decide +kernel) (good_php_insert_small (C := first) (U := a8590459402) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u134349322 a8590459402 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590459394 a8590459394 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459394 a8590459402 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590459402) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u134349322 a8590459402 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8590459426 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590459426) (good_php_transport p5_01423 p4_0213 RUPResearch.KernelBase.u537002506 a8590459426 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8590459522 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590459522) (good_php_transport p5_01423 p4_0312 RUPResearch.KernelBase.u537002506 a8590459522 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8590459394 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459394 a8590461442 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590461442) (good_php_transport p5_10423 p4_0123 RUPResearch.KernelBase.u134349322 a8590461442 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8590467586 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590467586) (good_php_transport p5_10423 p4_0213 RUPResearch.KernelBase.u537002506 a8590467586 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8590492162 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590492162) (good_php_transport p5_10423 p4_0312 RUPResearch.KernelBase.u537002506 a8590492162 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8590590466 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590590466) (good_php_transport p5_20143 p4_0123 RUPResearch.KernelBase.u33686026 a8590590466 (by decide +kernel) RUPResearch.KernelBase.good33686026) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8590459394 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459394 a8592556546 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8592556546) (good_php_transport p5_20143 p4_1203 RUPResearch.KernelBase.u538976266 a8592556546 (by decide +kernel) RUPResearch.KernelBase.good538976266) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8598848002 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8598848002) (good_php_transport p5_20143 p4_1302 RUPResearch.KernelBase.u538976266 a8598848002 (by decide +kernel) RUPResearch.KernelBase.good538976266) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8624013826 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8624013826) (good_php_transport p5_01342 p4_0123 RUPResearch.KernelBase.u34393424386 a8624013826 (by decide +kernel) RUPResearch.KernelBase.good34393424386) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8724677122 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8724677122) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u34494087682 a8724677122 (by decide +kernel) RUPResearch.KernelBase.good34494087682) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a9127330306 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a9127330306) (good_php_transport p5_01423 p4_0123 RUPResearch.KernelBase.u137573302786 a9127330306 (by decide +kernel) RUPResearch.KernelBase.good137573302786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a10737943042 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a10737943042) (good_php_transport p5_01423 p4_0132 RUPResearch.KernelBase.u137573302786 a10737943042 (by decide +kernel) RUPResearch.KernelBase.good137573302786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a8590459394 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590459394 a42950197762 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a42950197762) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u134349322 a42950197762 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a146029412866 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a146029412866) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u537002506 a146029412866 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590459394 a558346273282 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a558346273282) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u537002506 a558346273282 (by decide +kernel) RUPResearch.KernelBase.good537002506) (by decide +kernel)))

theorem r47 : RobS (insert first (PHP 5 4)) 1 (↑a8590460930 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8590460930 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590460930 a8590460938 (by decide +kernel) (good_php_insert_small (C := first) (U := a8590460938) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u134349322 a8590460938 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590460930 a8590460930 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590460930 a8590460938 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590460938) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u134349322 a8590460938 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8590460962 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590460962) (good_php_transport p5_01243 p4_0213 RUPResearch.KernelBase.u35659786 a8590460962 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8590461058 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590461058) (good_php_transport p5_01243 p4_0312 RUPResearch.KernelBase.u35659786 a8590461058 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8590461442 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590461442) (good_php_transport p5_10423 p4_0123 RUPResearch.KernelBase.u134349322 a8590461442 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8590460930 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590460930 a8590469122 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590469122) (good_php_transport p5_10423 p4_1203 RUPResearch.KernelBase.u35659786 a8590469122 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8590493698 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590493698) (good_php_transport p5_10423 p4_1302 RUPResearch.KernelBase.u35659786 a8590493698 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8590592002 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8590592002) (good_php_transport p5_20413 p4_0123 RUPResearch.KernelBase.u134349322 a8590592002 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8590460930 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590460930 a8592558082 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8592558082) (good_php_transport p5_20413 p4_1203 RUPResearch.KernelBase.u35659786 a8592558082 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8598849538 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8598849538) (good_php_transport p5_20413 p4_1302 RUPResearch.KernelBase.u35659786 a8598849538 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8624015362 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8624015362) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u34494087682 a8624015362 (by decide +kernel) RUPResearch.KernelBase.good34494087682) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8724678658 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a8724678658) (good_php_transport p5_12304 p4_1023 RUPResearch.KernelBase.u34494087682 a8724678658 (by decide +kernel) RUPResearch.KernelBase.good34494087682) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a9127331842 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a9127331842) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u137573696002 a9127331842 (by decide +kernel) RUPResearch.KernelBase.good137573696002) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a10737944578 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a10737944578) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u137573696002 a10737944578 (by decide +kernel) RUPResearch.KernelBase.good137573696002) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a8590460930 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590460930 a42950199298 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a42950199298) (good_php_transport p5_41203 p4_1023 RUPResearch.KernelBase.u134349322 a42950199298 (by decide +kernel) RUPResearch.KernelBase.good134349322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a146029414402 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a146029414402) (good_php_transport p5_41203 p4_0213 RUPResearch.KernelBase.u35659786 a146029414402 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8590460930 a558346274818 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_small (C := first) (U := a558346274818) (good_php_transport p5_41203 p4_0312 RUPResearch.KernelBase.u35659786 a558346274818 (by decide +kernel) RUPResearch.KernelBase.good35659786) (by decide +kernel)))

#print axioms r47

end RUPResearch.KernelLearned1
