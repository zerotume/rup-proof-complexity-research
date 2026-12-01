import KernelLearned1Node15

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r128 : RobS (insert first (PHP 5 4)) 3 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934600 a8589934602 (by decide +kernel) r95)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934600 a8589934602 ((0,0),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a8589934632 ((0,2),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a8589934600 a8589934728 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8589934632 a8589934728 (by decide +kernel) (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a8589934600 a8589935112 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8589936642 a8589935112 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934600 a8589936648 ((1,1),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a8589934600 a8589942792 ((1,2),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a8589934600 a8589967368 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8589942792 a8589967368 (by decide +kernel) (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a8589934600 a8590065672 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8589936642 a8590065672 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934600 a8590458888 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589936648 a8590458888 (by decide +kernel) (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a8589934600 a8592031752 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8589942792 a8592031752 (by decide +kernel) (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a8589934600 a8598323208 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a8589942792 a8598323208 (by decide +kernel) (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a8589934600 a8623489032 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a8589936642 a8623489032 (by decide +kernel) (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a8589934600 a8724152328 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589936648 a8724152328 (by decide +kernel) (by decide +kernel) r101))
  · exact Or.inl (branch_weaken a8589934600 a9126805512 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8589942792 a9126805512 (by decide +kernel) (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a8589934600 a10737418248 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0132 first a8589942792 a10737418248 (by decide +kernel) (by decide +kernel) r107))
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a42949672968 ((4,1),false) (by decide +kernel) (by decide +kernel) r89)
  · exact Or.inl (branch_weaken a8589934600 a146028888072 ((4,2),false) (by decide +kernel) (by decide +kernel) r91)
  · exact Or.inl (branch_weaken a8589934600 a558345748488 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a146028888072 a558345748488 (by decide +kernel) (by decide +kernel) r91))

theorem r129 : RobS (insert first (PHP 5 4)) 3 (↑a34359738370 : Set (Literal (Fin 5 × Fin 4))) := by
  exact rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738370) (by decide +kernel) (transport p5_04123 p4_0123 a2050 a34359738370 (by decide +kernel) RUPResearch.KernelBase.r40)

theorem r130 : RobS (insert first (PHP 5 4)) 3 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a40 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a40 a551911719018 (by decide +kernel) r122)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a40 a551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a40 a40 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a40 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a40 a8623620777 ((0,3),false) (by decide +kernel) (by decide +kernel) r123)
  · exact Or.inl (branch_weaken a40 a552 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10242 a552 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a40 a2088 ((1,1),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a40 a8232 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a40 a32808 ((1,3),false) (by decide +kernel) (by decide +kernel) r112)
  · exact Or.inl (branch_weaken a40 a131112 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a10242 a131112 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a40 a524328 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2088 a524328 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a40 a2097192 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a2088 a2097192 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a40 a8388648 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a32808 a8388648 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a40 a33554472 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a10242 a33554472 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a40 a134217768 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2088 a134217768 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a40 a536870952 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0213 first a2088 a536870952 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a40 a2147483688 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a32808 a2147483688 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a40 a8589934632 ((4,0),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a40 a34359738408 ((4,1),false) (by decide +kernel) (by decide +kernel) r92)
  · exact Or.inl (branch_weaken a40 a137438953512 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359738408 a137438953512 (by decide +kernel) (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a40 a549755813928 ((4,3),false) (by decide +kernel) (by decide +kernel) r93)

theorem r131 : RobS (insert first (PHP 5 4)) 3 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a10 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10 a551911719018 (by decide +kernel) r122)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10 a10 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10 a551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) r122)
  · exact Or.inl (branch_weaken a10 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a10 a522 ((1,0),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a10 a2058 ((1,1),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a10 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a10 a32778 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8202 a32778 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10 a131082 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a522 a131082 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a10 a524298 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2058 a524298 (by decide +kernel) (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10 a2097162 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8202 a2097162 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10 a8388618 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a8202 a8388618 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10 a33554442 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a522 a33554442 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a10 a134217738 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2058 a134217738 (by decide +kernel) (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10 a536870922 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8202 a536870922 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10 a2147483658 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0132 first a8202 a2147483658 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a10 a8589934602 ((4,0),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a10 a34359738378 ((4,1),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a10 a137438953482 ((4,2),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a10 a549755813898 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137438953482 a549755813898 (by decide +kernel) (by decide +kernel) r97))

theorem r132 : RobS (insert first (PHP 5 4)) 3 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2056 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2056 a2058 (by decide +kernel) r110)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2056 a2058 ((0,0),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a2056 a2056 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a2088 ((0,2),false) (by decide +kernel) (by decide +kernel) r109)
  · exact Or.inl (branch_weaken a2056 a2184 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2088 a2184 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a2056 a2568 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2058 a2568 (by decide +kernel) (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a2056 a2056 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2056 a10248 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a2056 a34824 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0132 first a2088 a34824 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a2056 a133128 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a526338 a133128 (by decide +kernel) (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2056 a526344 ((2,1),false) (by decide +kernel) (by decide +kernel) r115)
  · exact Or.inl (branch_weaken a2056 a2099208 ((2,2),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a2056 a8390664 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2099208 a8390664 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2056 a33556488 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a526338 a33556488 (by decide +kernel) (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2056 a134219784 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a526344 a134219784 (by decide +kernel) (by decide +kernel) r115))
  · exact Or.inl (branch_weaken a2056 a536872968 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a2099208 a536872968 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2056 a2147485704 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2099208 a2147485704 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a2056 a8589936648 ((4,0),false) (by decide +kernel) (by decide +kernel) r101)
  · exact Or.inl (branch_weaken a2056 a34359740424 ((4,1),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a2056 a137438955528 ((4,2),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a2056 a549755815944 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137438955528 a549755815944 (by decide +kernel) (by decide +kernel) r99))

theorem r133 : RobS (insert first (PHP 5 4)) 3 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a514 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a514 a522 (by decide +kernel) r111)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a514 a514 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a522 ((0,1),false) (by decide +kernel) (by decide +kernel) r111)
  · exact Or.inl (branch_weaken a514 a546 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a522 a546 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a514 a642 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a522 a642 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a514 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a514 a2562 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a514 a8706 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a522 a8706 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a514 a33282 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a522 a33282 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a514 a131586 ((2,0),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a514 a524802 ((2,1),false) (by decide +kernel) (by decide +kernel) r119)
  · exact Or.inl (branch_weaken a514 a2097666 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a524802 a2097666 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a514 a8389122 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a524802 a8389122 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a514 a33554946 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a131586 a33554946 (by decide +kernel) (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a514 a134218242 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a524802 a134218242 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a514 a536871426 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0213 first a524802 a536871426 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a514 a2147484162 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0312 first a524802 a2147484162 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a514 a8589935106 ((4,0),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a514 a34359738882 ((4,1),false) (by decide +kernel) (by decide +kernel) r102)
  · exact Or.inl (branch_weaken a514 a137438953986 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359738882 a137438953986 (by decide +kernel) (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a514 a549755814402 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a34359738882 a549755814402 (by decide +kernel) (by decide +kernel) r102))

theorem r134 : RobS (insert first (PHP 5 4)) 3 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8200 a8202 (by decide +kernel) r113)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8200 a8202 ((0,0),false) (by decide +kernel) (by decide +kernel) r113)
  · exact Or.inl (branch_weaken a8200 a8200 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a8232 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2088 a8232 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a8200 a8328 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a32808 a8328 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8200 a8712 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a8202 a8712 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a8200 a10248 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2088 a10248 (by decide +kernel) (by decide +kernel) r109))
  · exact Or.inl (branch_weaken a8200 a8200 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8200 a40968 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0231 first a32808 a40968 (by decide +kernel) (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a8200 a139272 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a2099202 a139272 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a8200 a532488 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2099208 a532488 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a8200 a2105352 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_12034 p4_0213 first a2099208 a2105352 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a8200 a8396808 ((2,3),false) (by decide +kernel) (by decide +kernel) r120)
  · exact Or.inl (branch_weaken a8200 a33562632 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a2099202 a33562632 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a8200 a134225928 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2099208 a134225928 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a8200 a536879112 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_13024 p4_0213 first a2099208 a536879112 (by decide +kernel) (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a8200 a2147491848 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8396808 a2147491848 (by decide +kernel) (by decide +kernel) r120))
  · exact Or.inl (branch_weaken a8200 a8589942792 ((4,0),false) (by decide +kernel) (by decide +kernel) r107)
  · exact Or.inl (branch_weaken a8200 a34359746568 ((4,1),false) (by decide +kernel) (by decide +kernel) r103)
  · exact Or.inl (branch_weaken a8200 a137438961672 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a34359746568 a137438961672 (by decide +kernel) (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a8200 a549755822088 ((4,3),false) (by decide +kernel) (by decide +kernel) r104)

theorem r135 : RobS (insert first (PHP 5 4)) 3 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2050 a2058 (by decide +kernel) r110)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2050 a2050 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a2058 ((0,1),false) (by decide +kernel) (by decide +kernel) r110)
  · exact Or.inl (branch_weaken a2050 a2082 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a8202 a2082 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2050 a2178 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8202 a2178 (by decide +kernel) (by decide +kernel) r113))
  · exact Or.inl (branch_weaken a2050 a2562 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a522 a2562 (by decide +kernel) (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a2050 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2050 a10242 ((1,2),false) (by decide +kernel) (by decide +kernel) r114)
  · exact Or.inl (branch_weaken a2050 a34818 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a10242 a34818 (by decide +kernel) (by decide +kernel) r114))
  · exact Or.inl (branch_weaken a2050 a133122 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a524802 a133122 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a2050 a526338 ((2,1),false) (by decide +kernel) (by decide +kernel) r118)
  · exact Or.inl (branch_weaken a2050 a2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r121)
  · exact Or.inl (branch_weaken a2050 a8390658 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2099202 a8390658 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2050 a33556482 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a524802 a33556482 (by decide +kernel) (by decide +kernel) r119))
  · exact Or.inl (branch_weaken a2050 a134219778 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a526338 a134219778 (by decide +kernel) (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a2050 a536872962 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a2099202 a536872962 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2050 a2147485698 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0132 first a2099202 a2147485698 (by decide +kernel) (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a2050 a8589936642 ((4,0),false) (by decide +kernel) (by decide +kernel) r106)
  · exact Or.inl (branch_weaken a2050 a34359740418 ((4,1),false) (by decide +kernel) (by decide +kernel) r105)
  · exact Or.inl (branch_weaken a2050 a137438955522 ((4,2),false) (by decide +kernel) (by decide +kernel) r108)
  · exact Or.inl (branch_weaken a2050 a549755815938 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137438955522 a549755815938 (by decide +kernel) (by decide +kernel) r108))

#print axioms r135

end RUPResearch.KernelLearned1
